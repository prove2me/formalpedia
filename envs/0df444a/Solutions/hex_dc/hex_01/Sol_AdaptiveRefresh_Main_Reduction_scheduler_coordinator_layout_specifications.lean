-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_coordinator_layout_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-16T08:40:49.688762+00:00
-- url     : https://prove2.me/submissions/63893586-5041-447c-a423-6261603fb490

import Definitions.hex_e1.hex_e5.Def_AdaptiveRefresh_Main_Reduction_SchedulerCoordinatorLayout
import Theorems.hex_71.hex_6a.Thm_AdaptiveRefresh_Main_Reduction_scheduler_child_context_specifications

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 900000
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

private theorem coordinatorImportedParkLength : (∀ (base : ℕ) (regs : List (Bool × ℕ)),
    (schedulerParkCode base regs).length = 14*regs.length+24) :=
  scheduler_child_context_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

open private coreAt from Definitions.hex_e1.hex_e5.Def_AdaptiveRefresh_Main_Reduction_SchedulerCoordinatorLayout

private theorem schedulerRestore_size (base : ℕ) (regs : List (Bool × ℕ)) :
    (restoreChildRegistersCode base regs).length = (restoreChildRegistersCode 0 regs).length := by
  induction regs generalizing base with
  | nil => rfl
  | cons reg regs ih =>
    obtain ⟨bank,index⟩ := reg
    simp only [restoreChildRegistersCode,List.length_append,List.length_map,ih]

private theorem schedulerMount_size (base : ℕ) (regs : List (Bool × ℕ)) :
    (schedulerMountCode base regs).length = (schedulerMountCode 0 regs).length := by
  simp only [schedulerMountCode,List.length_append,List.length_map,schedulerRestore_size]

private theorem schedulerCallback_size (base dispatch : ℕ) (regs : List (Bool × ℕ)) :
    (schedulerDecompositionCallback base dispatch regs).length =
      (schedulerDecompositionCallback 0 0 regs).length := by
  simp [schedulerDecompositionCallback,coreAt,coordinatorImportedParkLength]

open private relocateKernel from Definitions.hex_ca.hex_c7.Def_AdaptiveRefresh_Main_Reduction_SchedulerIndexedReconciliation

private theorem schedulerSelectPiece_length (base : ℕ) :
    (schedulerSelectPiece base).length = 16 := rfl

private theorem schedulerErase_size (base resume : ℕ) (regs : List (Bool × ℕ)) :
    (schedulerEraseCode base resume regs).length = (schedulerEraseCode 0 0 regs).length := by
  simp [schedulerEraseCode,schedulerSelectPiece_length,schedulerMount_size,schedulerChildHeightCode,relocateKernel]

open private writeUnitWeights from Definitions.hex_dd.hex_d8.Def_AdaptiveRefresh_Main_Reduction_SchedulerDecomposerInputs
open private birthNaturalInputCode birthParentsCode from Definitions.hex_e1.hex_e5.Def_AdaptiveRefresh_Main_Reduction_SchedulerCoordinatorLayout

private theorem schedulerBirthLaunch_size (base entry : ℕ) (regs : List (Bool × ℕ)) :
    (schedulerBirthLaunchCode base entry regs).length = (schedulerBirthLaunchCode 0 0 regs).length := by
  simp [schedulerBirthLaunchCode,schedulerBirthCode,birthInstallCode,birthDirectoryCode,birthHeadCode,birthMountCode,
    birthStartChildCode,schedulerRestore_size,writeUnitWeights,birthNaturalInputCode,birthParentsCode]

private theorem schedulerPublish_size (base resume : ℕ) (regs : List (Bool × ℕ)) :
    (schedulerPublishCode base resume regs).length = (schedulerPublishCode 0 0 regs).length := by
  simp [schedulerPublishCode,unweightedUpdateGuard,schedulerMount_size,decomposerUpdateSetup,copyDecomposerNatCode]

private theorem coordinatorPrepassLength (base retire replay : ℕ) :
    (schedulerFramePrepassCode base retire replay).length = 113 := rfl

private theorem coordinatorChecked_SchedulerBlockAt_of_fetch {P : OnlineProgram} {address : ℕ} {code : OnlineProgram}
    (room : address+code.length ≤ P.length)
    (fetch : ∀ i < code.length, P[address+i]? = code[i]?) :
    SchedulerBlockAt P address code := by
  let pre := P.take address
  let post := P.drop (address+code.length)
  have current : (P.drop address).take code.length = code := by
    apply List.ext_getElem?
    intro i
    by_cases inside : i < code.length
    · simpa only [List.getElem?_take,if_pos inside,List.getElem?_drop] using fetch i inside
    · rw [List.getElem?_eq_none (List.length_take_le _ _ |>.trans (by omega)),List.getElem?_eq_none (by omega)]
  exact ⟨pre,post,List.length_take_of_le (by omega),by
    calc
      P = (P.take address) ++ P.drop address := (List.take_append_drop _ _).symm
      _ = (P.take address) ++ ((P.drop address).take code.length ++ (P.drop address).drop code.length) := by
        exact congrArg (P.take address ++ ·) (List.take_append_drop code.length (P.drop address)).symm
      _ = pre++code++post := by rw [current,List.drop_drop,List.append_assoc]⟩

private theorem coordinatorChecked_SchedulerBlockAt_transfer {P Q : OnlineProgram} {address : ℕ} {code : OnlineProgram}
    (located : SchedulerBlockAt P address code) (room : address+code.length ≤ Q.length)
    (agrees : ∀ i, address ≤ i → i < address+code.length → Q[i]? = P[i]?) :
    SchedulerBlockAt Q address code := by
  obtain ⟨pre,post,len,rfl⟩ := located
  apply coordinatorChecked_SchedulerBlockAt_of_fetch room
  intro i hi
  rw [agrees (address+i) (by omega) (by omega),← len,List.append_assoc,
    List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,List.getElem?_append_left hi]

private theorem coordinatorChecked_SchedulerBlockAt_append {P : OnlineProgram} {address : ℕ} {code : OnlineProgram}
    (located : SchedulerBlockAt P address code) (extra : OnlineProgram) :
    SchedulerBlockAt (P++extra) address code := by
  obtain ⟨pre,post,length,rfl⟩ := located
  exact ⟨pre,post++extra,length,by simp [List.append_assoc]⟩

private theorem coordinatorChecked_SchedulerBlockAt_set_outside {P : OnlineProgram} {address index : ℕ} {code : OnlineProgram}
    (located : SchedulerBlockAt P address code)
    (outside : index < address ∨ address+code.length ≤ index) (op : OnlineInstruction) :
    SchedulerBlockAt (P.set index op) address code := by
  apply coordinatorChecked_SchedulerBlockAt_transfer located
  · obtain ⟨_,_,length,layout⟩ := located
    rw [List.length_set,layout]
    simp only [List.length_append,length]
    omega
  · intro j lower upper
    exact List.getElem?_set_ne (by omega)

private theorem coordinatorChecked_SchedulerBlockAt_set_inside {P : OnlineProgram} {address offset : ℕ} {code : OnlineProgram}
    (located : SchedulerBlockAt P address code) (inside : offset < code.length) (op : OnlineInstruction) :
    SchedulerBlockAt (P.set (address+offset) op) address (code.set offset op) := by
  obtain ⟨pre,post,length,rfl⟩ := located
  refine ⟨pre,post,length,?_⟩
  rw [List.append_assoc,List.set_append_right _ _ (by omega : pre.length ≤ address+offset),
    show address+offset-pre.length = offset by omega,List.set_append_left _ _ inside,List.append_assoc]

private theorem coordinatorChecked_schedulerCoordinator_live_blocks (front : OnlineProgram) (entry : ℕ) (targets : List ℕ)
    (regs : List (Bool × ℕ)) (retire reconcile : SchedulerEditHandler) :
    let base := front.length
    let loc := schedulerCoordinatorLocations base targets regs retire reconcile
    let P := front ++ schedulerCoordinatorProgram base entry targets regs retire reconcile true
    SchedulerBlockAt P base (schedulerDecompositionCallback base loc.prepass regs) ∧
    SchedulerBlockAt P loc.retire (retire.code loc.retire loc.prepass) ∧
    SchedulerBlockAt P loc.erase (schedulerEraseCode loc.erase loc.resume regs) ∧
    SchedulerBlockAt P loc.birth (schedulerBirthLaunchCode loc.birth entry regs) ∧
    SchedulerBlockAt P loc.publish (schedulerPublishCode loc.publish loc.resume regs) ∧
    SchedulerBlockAt P loc.child ((schedulerParkCode loc.child regs).map .core ++ reconcile.code loc.reconcile loc.replay) ∧
    SchedulerBlockAt P loc.resume ((resumeDispatchCode loc.resume targets).map .core) := by
  let base := front.length
  let loc := schedulerCoordinatorLocations base targets regs retire reconcile
  let root := schedulerDecompositionCallback base loc.prepass regs
  let dispatch := (schedulerEditDispatchCode loc.dispatch loc.publish loc.retire loc.erase loc.birth).map OnlineInstruction.core
  let retireCode := retire.code loc.retire loc.prepass
  let eraseCode := schedulerEraseCode loc.erase loc.resume regs
  let birthCode := schedulerBirthLaunchCode loc.birth entry regs
  let publish := schedulerPublishCode loc.publish loc.resume regs
  let park := (schedulerParkCode loc.child regs).map OnlineInstruction.core
  let changeRows := reconcile.code loc.reconcile loc.replay
  let resume := (resumeDispatchCode loc.resume targets).map OnlineInstruction.core
  let passes := (schedulerFramePrepassCode loc.prepass loc.retire loc.replay ++
    schedulerFrameReplayCode loc.replay loc.publish loc.erase loc.birth).map OnlineInstruction.core
  let beforeRetire := front++root++dispatch
  let beforeErase := beforeRetire++retireCode
  let beforeBirth := beforeErase++eraseCode
  let beforePublish := beforeBirth++birthCode
  let beforeChild := beforePublish++publish
  let beforeResume := beforeChild++park++changeRows
  let P := front ++ schedulerCoordinatorProgram base entry targets regs retire reconcile true
  have full : P = beforeResume++resume++passes := by
    simp only [P,schedulerCoordinatorProgram,beforeResume,beforeChild,beforePublish,beforeBirth,beforeErase,beforeRetire,
      root,dispatch,retireCode,eraseCode,birthCode,publish,park,changeRows,resume,passes,loc,base,if_true,List.append_assoc]
  have dispatchLen : dispatch.length = 26 := rfl
  have retireLen : beforeRetire.length = loc.retire := by
    simp [beforeRetire,root,dispatchLen,loc,schedulerCoordinatorLocations,schedulerCallback_size,base]
    rfl
  have eraseLen : beforeErase.length = loc.erase := by
    simp [beforeErase,retireLen,retireCode,retire.size,loc,schedulerCoordinatorLocations]
  have birthLen : beforeBirth.length = loc.birth := by
    simp [beforeBirth,eraseLen,eraseCode,schedulerErase_size,loc,schedulerCoordinatorLocations]
  have publishLen : beforePublish.length = loc.publish := by
    simp [beforePublish,birthLen,birthCode,schedulerBirthLaunch_size,loc,schedulerCoordinatorLocations]
  have childLen : beforeChild.length = loc.child := by
    simp [beforeChild,publishLen,publish,schedulerPublish_size,loc,schedulerCoordinatorLocations]
  have resumeLen : beforeResume.length = loc.resume := by
    simp [beforeResume,childLen,park,changeRows,coordinatorImportedParkLength,reconcile.size,loc,
      schedulerCoordinatorLocations,Nat.add_assoc]
  refine ⟨⟨front,dispatch++retireCode++eraseCode++birthCode++publish++park++changeRows++resume++passes,rfl,?_⟩,
    ⟨beforeRetire,eraseCode++birthCode++publish++park++changeRows++resume++passes,retireLen,?_⟩,
    ⟨beforeErase,birthCode++publish++park++changeRows++resume++passes,eraseLen,?_⟩,
    ⟨beforeBirth,publish++park++changeRows++resume++passes,birthLen,?_⟩,
    ⟨beforePublish,park++changeRows++resume++passes,publishLen,?_⟩,
    ⟨beforeChild,resume++passes,childLen,?_⟩,⟨beforeResume,passes,resumeLen,full⟩⟩
  all_goals change P = _
  all_goals rw [full]
  all_goals simp only [beforeResume,beforeChild,beforePublish,beforeBirth,beforeErase,beforeRetire,
    root,dispatch,retireCode,eraseCode,birthCode,publish,park,changeRows,resume,passes,loc,base,
    List.append_assoc]


private theorem coordinatorChecked_schedulerCoordinator_passes_split (base childEntry : ℕ) (targets : List ℕ)
    (regs : List (Bool × ℕ)) (retire reconcile : SchedulerEditHandler) :
    let loc := schedulerCoordinatorLocations base targets regs retire reconcile
    ∃ before replayPrefix : OnlineProgram,
      schedulerCoordinatorProgram base childEntry targets regs retire reconcile true =
        before ++ ((schedulerFramePrepassCode loc.prepass loc.retire loc.replay ++
          schedulerFrameReplayCode loc.replay loc.publish loc.erase loc.birth).map .core) ∧
      base+before.length = loc.prepass ∧ base+replayPrefix.length = loc.replay ∧
      replayPrefix = before ++ (schedulerFramePrepassCode loc.prepass loc.retire loc.replay).map .core := by
  let loc := schedulerCoordinatorLocations base targets regs retire reconcile
  let before : OnlineProgram := schedulerDecompositionCallback base loc.prepass regs ++
    (schedulerEditDispatchCode loc.dispatch loc.publish loc.retire loc.erase loc.birth).map .core ++
    retire.code loc.retire loc.prepass ++ schedulerEraseCode loc.erase loc.resume regs ++
    schedulerBirthLaunchCode loc.birth childEntry regs ++ schedulerPublishCode loc.publish loc.resume regs ++
    (schedulerParkCode loc.child regs).map .core ++ reconcile.code loc.reconcile loc.replay ++
    (resumeDispatchCode loc.resume targets).map .core
  refine ⟨before,before ++ (schedulerFramePrepassCode loc.prepass loc.retire loc.replay).map .core,?_,?_,?_,rfl⟩
  · rfl
  · have dispatchWords (a b c d e : ℕ) : (schedulerEditDispatchCode a b c d e).length = 26 := rfl
    simp only [before,loc,schedulerCoordinatorLocations,List.length_append,List.length_map,retire.size,
      reconcile.size,dispatchWords,schedulerCallback_size,schedulerErase_size,schedulerBirthLaunch_size,
      schedulerPublish_size,coordinatorImportedParkLength]
    omega
  · have dispatchWords (a b c d e : ℕ) : (schedulerEditDispatchCode a b c d e).length = 26 := rfl
    simp only [before,loc,schedulerCoordinatorLocations,List.length_append,List.length_map,retire.size,
      reconcile.size,dispatchWords,schedulerCallback_size,schedulerErase_size,schedulerBirthLaunch_size,
      schedulerPublish_size,coordinatorImportedParkLength,coordinatorPrepassLength]
    omega


private theorem coordinatorChecked_schedulerCoordinator_publish_split (base childEntry : ℕ) (targets : List ℕ)
    (regs : List (Bool × ℕ)) (retire reconcile : SchedulerEditHandler) :
    let loc := schedulerCoordinatorLocations base targets regs retire reconcile
    ∃ before after : OnlineProgram,
      schedulerCoordinatorProgram base childEntry targets regs retire reconcile true =
        before ++ schedulerPublishCode loc.publish loc.resume regs ++ after ∧
      base+before.length = loc.publish := by
  let loc := schedulerCoordinatorLocations base targets regs retire reconcile
  let before : OnlineProgram := schedulerDecompositionCallback base loc.prepass regs ++
    (schedulerEditDispatchCode loc.dispatch loc.publish loc.retire loc.erase loc.birth).map .core ++
    retire.code loc.retire loc.prepass ++ schedulerEraseCode loc.erase loc.resume regs ++
    schedulerBirthLaunchCode loc.birth childEntry regs
  let after : OnlineProgram := (schedulerParkCode loc.child regs).map .core ++
    reconcile.code loc.reconcile loc.replay ++ (resumeDispatchCode loc.resume targets).map .core ++
    (schedulerFramePrepassCode loc.prepass loc.retire loc.replay ++
      schedulerFrameReplayCode loc.replay loc.publish loc.erase loc.birth).map .core
  refine ⟨before,after,?_,?_⟩
  · simp only [schedulerCoordinatorProgram,before,after,loc,if_true,List.append_assoc]
  · have dispatchWords (a b c d e : ℕ) : (schedulerEditDispatchCode a b c d e).length = 26 := rfl
    simp only [before,loc,schedulerCoordinatorLocations,List.length_append,List.length_map,retire.size,
      dispatchWords,schedulerCallback_size,schedulerErase_size,schedulerBirthLaunch_size]
    omega

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction

theorem solution :
  (∀ {P : OnlineProgram} {address : ℕ} {code : OnlineProgram}
    (room : address+code.length ≤ P.length)
    (fetch : ∀ i < code.length, P[address+i]? = code[i]?),
    SchedulerBlockAt P address code) ∧
  (∀ {P Q : OnlineProgram} {address : ℕ} {code : OnlineProgram}
    (located : SchedulerBlockAt P address code) (room : address+code.length ≤ Q.length)
    (agrees : ∀ i, address ≤ i → i < address+code.length → Q[i]? = P[i]?),
    SchedulerBlockAt Q address code) ∧
  (∀ {P : OnlineProgram} {address : ℕ} {code : OnlineProgram}
    (located : SchedulerBlockAt P address code) (extra : OnlineProgram),
    SchedulerBlockAt (P++extra) address code) ∧
  (∀ {P : OnlineProgram} {address index : ℕ} {code : OnlineProgram}
    (located : SchedulerBlockAt P address code)
    (outside : index < address ∨ address+code.length ≤ index) (op : OnlineInstruction),
    SchedulerBlockAt (P.set index op) address code) ∧
  (∀ {P : OnlineProgram} {address offset : ℕ} {code : OnlineProgram}
    (located : SchedulerBlockAt P address code) (inside : offset < code.length) (op : OnlineInstruction),
    SchedulerBlockAt (P.set (address+offset) op) address (code.set offset op)) ∧
  (∀ (front : OnlineProgram) (entry : ℕ) (targets : List ℕ)
    (regs : List (Bool × ℕ)) (retire reconcile : SchedulerEditHandler),
    let base := front.length
    let loc := schedulerCoordinatorLocations base targets regs retire reconcile
    let P := front ++ schedulerCoordinatorProgram base entry targets regs retire reconcile true
    SchedulerBlockAt P base (schedulerDecompositionCallback base loc.prepass regs) ∧
    SchedulerBlockAt P loc.retire (retire.code loc.retire loc.prepass) ∧
    SchedulerBlockAt P loc.erase (schedulerEraseCode loc.erase loc.resume regs) ∧
    SchedulerBlockAt P loc.birth (schedulerBirthLaunchCode loc.birth entry regs) ∧
    SchedulerBlockAt P loc.publish (schedulerPublishCode loc.publish loc.resume regs) ∧
    SchedulerBlockAt P loc.child ((schedulerParkCode loc.child regs).map .core ++ reconcile.code loc.reconcile loc.replay) ∧
    SchedulerBlockAt P loc.resume ((resumeDispatchCode loc.resume targets).map .core)) ∧
  (∀ (base childEntry : ℕ) (targets : List ℕ)
    (regs : List (Bool × ℕ)) (retire reconcile : SchedulerEditHandler),
    let loc := schedulerCoordinatorLocations base targets regs retire reconcile
    ∃ before replayPrefix : OnlineProgram,
      schedulerCoordinatorProgram base childEntry targets regs retire reconcile true =
        before ++ ((schedulerFramePrepassCode loc.prepass loc.retire loc.replay ++
          schedulerFrameReplayCode loc.replay loc.publish loc.erase loc.birth).map .core) ∧
      base+before.length = loc.prepass ∧ base+replayPrefix.length = loc.replay ∧
      replayPrefix = before ++ (schedulerFramePrepassCode loc.prepass loc.retire loc.replay).map .core) ∧
  (∀ (base childEntry : ℕ) (targets : List ℕ)
    (regs : List (Bool × ℕ)) (retire reconcile : SchedulerEditHandler),
    let loc := schedulerCoordinatorLocations base targets regs retire reconcile
    ∃ before after : OnlineProgram,
      schedulerCoordinatorProgram base childEntry targets regs retire reconcile true =
        before ++ schedulerPublishCode loc.publish loc.resume regs ++ after ∧
      base+before.length = loc.publish) ∧
  (∀ (base dispatch : ℕ) (regs : List (Bool × ℕ)),
    (schedulerDecompositionCallback base dispatch regs).length =
      (schedulerDecompositionCallback 0 0 regs).length) ∧
  (∀ (base resume : ℕ) (regs : List (Bool × ℕ)),
    (schedulerEraseCode base resume regs).length = (schedulerEraseCode 0 0 regs).length) ∧
  (∀ (base entry : ℕ) (regs : List (Bool × ℕ)),
    (schedulerBirthLaunchCode base entry regs).length = (schedulerBirthLaunchCode 0 0 regs).length) ∧
  (∀ (base resume : ℕ) (regs : List (Bool × ℕ)),
    (schedulerPublishCode base resume regs).length = (schedulerPublishCode 0 0 regs).length) :=
  ⟨@coordinatorChecked_SchedulerBlockAt_of_fetch, @coordinatorChecked_SchedulerBlockAt_transfer, @coordinatorChecked_SchedulerBlockAt_append, @coordinatorChecked_SchedulerBlockAt_set_outside, @coordinatorChecked_SchedulerBlockAt_set_inside, @coordinatorChecked_schedulerCoordinator_live_blocks, @coordinatorChecked_schedulerCoordinator_passes_split, @coordinatorChecked_schedulerCoordinator_publish_split, @schedulerCallback_size, @schedulerErase_size, @schedulerBirthLaunch_size, @schedulerPublish_size⟩

#print axioms solution
