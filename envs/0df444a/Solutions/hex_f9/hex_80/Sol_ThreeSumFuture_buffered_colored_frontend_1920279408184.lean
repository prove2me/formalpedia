-- Prove2me | solution 1 for ThreeSumFuture.buffered_colored_frontend_1920279408184
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T08:42:30.091911+00:00
-- url     : https://prove2.me/submissions/59d51254-dc79-4593-8ec7-65fcbdc7b628
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_73.hex_d8.Def_Submission_Weighted_Global_TernaryFastProgramResources
import Definitions.hex_00.hex_49.Def_Submission_Weighted_Global_TernaryFastProgramBudget
import Definitions.hex_97.hex_c7.Def_Submission_ThreeSumApsp_Lang_Tactics
import Definitions.hex_c6.hex_03.Def_Submission_ThreeSum_LightArgumentTable
import Definitions.hex_41.hex_26.Def_ThreeSumFuture_GroupedMomentReport
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Theorems.hex_37.hex_eb.Thm_ThreeSumFuture_uniform_colored_occupancy_1920279408184
import Theorems.hex_4c.hex_19.Thm_ThreeSumFuture_light_physical_singleton_report
import Theorems.hex_d3.hex_51.Thm_Light_Meets_of_body
import Theorems.hex_db.hex_15.Thm_Light_toNat_natCast_add_natCast
import Theorems.hex_03.hex_88.Thm_Light_Ends_callToThen
import Theorems.hex_87.hex_4e.Thm_Light_Ends_seqSelf
import Theorems.hex_4f.hex_fd.Thm_Light_Ends_skip
import Theorems.hex_91.hex_80.Thm_Light_Ends_skipLast
import Theorems.hex_5c.hex_56.Thm_Light_Ends_seqAssoc
import Theorems.hex_f3.hex_a8.Thm_Light_Ends_skipThen
import Theorems.hex_1a.hex_5f.Thm_ThreeSum_StageBounds_PowerBound_const
import Theorems.hex_04.hex_00.Thm_ThreeSum_StageBounds_PowerBound_mul
import Theorems.hex_96.hex_a5.Thm_ThreeSum_StageBounds_PowerBound_mono_exponent
import Theorems.hex_bf.hex_d6.Thm_ThreeSum_ColorClassLists_length_classList_le
import Theorems.hex_c5.hex_4f.Thm_ThreeSum_ColorClassLists_mem_negClassList
import Theorems.hex_d2.hex_4c.Thm_ThreeSum_Coloring_mem_negValues

attribute [local simp] Light.toNat_natCast_add_natCast

namespace ThreeSumFuture.OccupancyAssembly
open Light ThreeSum GroupedMomentReport
open scoped BigOperators

set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

def reportWorks (write : ℕ) (stmt : Stmt) : Prop :=
  ∀ {P : Program} {entry depth ta ca dst : ℕ} {lim : Limits},
    P[entry]?=some stmt → P[write]?=some (LightArgumentTable.stores 0 4) →
    ∀ (left right targets : List ℤ) (initial : ℕ → ℤ) (z : ℕ → ℤ) (c : ℕ → ℕ),
    (∀ i : Fin targets.length, z i=targets.get i) →
    (∀ i : Fin targets.length, 0<c i ↔ pairHit left right (targets.get i)) →
    (lim.space:ℤ)≤lim.word → depth<lim.depth → (4:ℤ)≤lim.word →
    (ta+targets.length≤dst ∨ dst+1+4*targets.length≤ta) →
    (ca+targets.length≤dst ∨ dst+1+4*targets.length≤ca) →
    ta+targets.length≤lim.space → ca+targets.length≤lim.space →
    dst+1+4*targets.length≤lim.space →
    (∀ j<targets.length, initial (ta+j)=z j) →
    (∀ j<targets.length, initial (ca+j)=(c j:ℤ)) →
    (∀ j<targets.length, |z j|≤lim.word) →
    (∀ j<targets.length, (c j:ℤ)≤lim.word) →
    (∀ j<targets.length, |(c j:ℤ)*z j|≤lim.word ∧ |(c j:ℤ)*z j*z j|≤lim.word) →
    (∀ j≤targets.length, ((∑ i ∈ Finset.range j, c i : ℕ):ℤ)≤lim.word) →
    Meets lim P entry depth [ta,ca,targets.length,dst] initial (300*targets.length+150)
      (fun r out => Certificate left right targets 1 dst lim.space 0 out r ∧
        SameOutside initial out dst (1+4*targets.length))

def tally (c : ℕ → ℕ) (j : ℕ) := ∑ i ∈ Finset.range j, c i

def pipeline (produce report : ℕ) : Stmt :=
  .call produce [v 0,v 1,v 2,v 3,v 4] 5 ;;
  .call report [v 4 +' k 1 +' k 4 *' v 1,
    v 4 +' k 1 +' k 5 *' v 1, v 5, v 4] 0

def occupancy (left right targets : List ℤ) (zbase cbase : ℕ) (out : ℕ → ℤ) : Prop :=
  ∀ i : Fin targets.length, out (zbase+i.val)=targets.get i ∧
    (out (cbase+i.val)=0 ∨ out (cbase+i.val)=1) ∧
    (out (cbase+i.val)=1 ↔ pairHit left right (targets.get i))

theorem binary_pipeline {P : Program} {entry producer report store depth : ℕ} {lim : Limits}
    (wrap : P[entry]?=some (pipeline producer report))
    {reportStmt : Stmt} (main : P[report]?=some reportStmt) (writer : P[store]?=some (LightArgumentTable.stores 0 4))
    (reportOK : reportWorks store reportStmt)
    (left right targets : List ℤ) (μ : ℕ → ℤ) (src n params fields dst keepEnd U T : ℕ)
    (ht : targets.length≤n) (hz : ∀ i : Fin targets.length, |targets.get i|≤(U:ℤ))
    (hdepth : depth+1<lim.depth) (hword : (lim.space:ℤ)≤lim.word) (h5 : (5:ℤ)≤lim.word)
    (hu : (U:ℤ)≤lim.word) (hu2 : (U:ℤ)*(U:ℤ)≤lim.word)
    (hspace : dst+1+6*n≤lim.space) (hkeep : keepEnd≤dst)
    (build : Meets lim P producer (depth+1) [src,n,params,fields,dst] μ T
      (fun m ν => m=(targets.length:ℤ) ∧ (∀ j<keepEnd, ν j=μ j) ∧
        occupancy left right targets (dst+1+4*n) (dst+1+5*n) ν)) :
    Meets lim P entry depth [src,n,params,fields,dst] μ (T+300*n+300)
      (fun r out => Certificate left right targets 1 dst lim.space 0 out r ∧
        ∀ j<keepEnd, out j=μ j) := by
  apply Meets.of_body wrap
  unfold pipeline
  focus
    (first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_)
    repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_
    refine Ends.callToThen build ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    on_goal -1 => (rintro m ν ⟨rfl,initialKeep,occ⟩; try with_unfolding_none refine Ends.skip ?_)
  let z (j : ℕ) := ν (dst+1+4*n+j)
  let c (j : ℕ) := (ν (dst+1+5*n+j)).toNat
  have labels (i : Fin targets.length) : z i=targets.get i := (occ i).1
  have readC (j : ℕ) (hj : j<targets.length) :
      ν (dst+1+5*n+j)=(c j:ℤ) := by
    rcases (occ ⟨j,hj⟩).2.1 with h|h <;> change ν (dst+1+5*n+j)=_ at h <;> simp [c,h]
  have binary (j : ℕ) (hj : j<targets.length) : c j=0 ∨ c j=1 := by
    rcases (occ ⟨j,hj⟩).2.1 with h|h <;> change ν (dst+1+5*n+j)=_ at h <;> simp [c,h]
  have valid (i : Fin targets.length) : 0<c i ↔ pairHit left right (targets.get i) := by
    rw [← (occ i).2.2,readC i i.isLt]
    rcases binary i i.isLt with h|h <;> simp [h]
  have hz' (j : ℕ) (hj : j<targets.length) : |z j|≤lim.word :=
    (show |z j|≤(U:ℤ) by rw [show z j=targets.get ⟨j,hj⟩ from labels ⟨j,hj⟩]; exact hz _).trans hu
  have moments (j : ℕ) (hj : j<targets.length) :
      |(c j:ℤ)*z j|≤lim.word ∧ |(c j:ℤ)*z j*z j|≤lim.word := by
    have bound : |z j|≤(U:ℤ) := by
      rw [show z j=targets.get ⟨j,hj⟩ from labels ⟨j,hj⟩]
      exact hz _
    rcases binary j hj with h|h
    · simp [h]; omega
    · simpa [h,abs_mul] using And.intro (bound.trans hu)
        ((mul_le_mul bound bound (abs_nonneg _) (by positivity)).trans hu2)
  have hs (j : ℕ) (hj : j≤targets.length) : (tally c j:ℤ)≤lim.word := by
    have small : tally c j≤j := calc
      _ ≤ ∑ _i ∈ Finset.range j, 1 := Finset.sum_le_sum (fun k hk => by
        have := binary k (lt_of_lt_of_le (Finset.mem_range.mp hk) hj); omega)
      _ = j := by simp
    omega
  have assembled := reportOK (ta:=dst+1+4*n) (ca:=dst+1+5*n) (dst:=dst)
    (depth:=depth+1) main writer left right targets ν z c labels valid hword hdepth (by omega)
    (Or.inr (by omega)) (Or.inr (by omega)) (by omega) (by omega) (by omega)
    (fun _ _ => rfl) readC hz' (fun j hj => by have := binary j hj; omega) moments hs
  focus
    (first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_)
    repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_
    refine Ends.callToThen assembled ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    on_goal -1 => (rintro r out ⟨ok,afterKeep⟩; try with_unfolding_none refine Ends.skip ?_)
  refine ⟨ok,?_⟩
  intro j hj
  exact (afterKeep _ (Or.inl (by omega))).trans (initialKeep _ hj)

end ThreeSumFuture.OccupancyAssembly



open Light ThreeSum StageBounds Filter
open ThreeSum.LightWeightedGlobalFastProgramProof (Receipt scanFree)


/-- Closure of the small-slack power bound under addition. The underlying
estimate is Wang's `Submission.ThreeSum.StageBounds.PowerBound.add_same`. -/
private theorem occupancyBudgetAdd {f g : ℕ → ℕ} {a : ℝ}
    (hf : PowerBound f a) (hg : PowerBound g a) :
    PowerBound (fun n => f n+g n) a := by
  intro d hd
  filter_upwards [hf (d/2) (by linarith), hg (d/2) (by linarith),
    (PowerBound.const 2) (d/2) (by linarith), eventually_ge_atTop (1:ℕ)] with n hfn hgn htwo hn
  have hnR : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  simp only [zero_add,Nat.cast_ofNat] at htwo
  rw [Nat.cast_add]
  calc
    _ ≤ 2*(n:ℝ)^(a+d/2) := by linarith
    _ ≤ (n:ℝ)^(d/2)*(n:ℝ)^(a+d/2) :=
      mul_le_mul_of_nonneg_right htwo (Real.rpow_nonneg hnR.le _)
    _ = (n:ℝ)^(a+d) := by rw [← Real.rpow_add hnR]; congr 1; ring


theorem solution :
    ∀ κ : ℕ,
      ∃ (m b p K cutoff entry cap : ℕ) (color : Program)
        (colorNeed : ℕ → ℕ → Need) (colorTime exceptionCount : ℕ → ℕ) (a : ℝ),
        0 < m ∧ 1 < WeightedGlobalCoverScale.outputSize m ∧
        1 < b ∧ p.Prime ∧ PolyNeed colorNeed ∧
        0 ≤ a ∧ a < ((1.920279408184 : ℚ) : ℝ) ∧ PowerBound colorTime a ∧
        PowerBound exceptionCount ((0.92026 : ℚ) : ℝ) ∧
        let M := WeightedGlobalCoverScale.outputSize m
        ∀ [Fact p.Prime] {lim : Limits} {n src free : ℕ} (x : Fin n → ℤ) (mem : ℕ → ℤ),
          cutoff ≤ n → 0 < n → src + n ≤ free →
          Seg mem src (List.ofFn x) → (∀ i, |x i| ≤ ((n ^ κ : ℕ) : ℤ)) →
          ∀ c < p ^ (LightWeightedGlobalDimensions.dim M b p K n (n ^ κ)),
          ∀ initialized, Receipt M b p K κ n free c mem initialized →
          ∀ (i : ℕ) (hi : i < ColorParameters.count (LightColorParametersCosts.width n))
            (input : ℕ → ℤ),
          Kept initialized input (scanFree M b p K κ n free) →
          Seg input (scanFree M b p K κ n free)
            (ColorParameters.fields (ColorParameters.parameter hi)) →
          ∀ depth, (colorNeed n (n ^ κ)).Ok lim (scanFree M b p K κ n free + 6) depth →
          Meets lim color entry depth
            [src, n, LightWeightedGlobalGlobalPrelude.params free, scanFree M b p K κ n free,
              scanFree M b p K κ n free + 6] input (colorTime n)
            (fun verdict out =>
              ThreeSumFuture.GroupedMomentReport.Certificate
                (ColorClassLists.classList (ColorParameters.parameter hi) x 0 1)
                (ColorClassLists.classList (ColorParameters.parameter hi) x 1 1)
                (ColorClassLists.classList (ColorParameters.parameter hi) x 2 (-1))
                cap (scanFree M b p K κ n free + 6) lim.space (exceptionCount n) out verdict ∧
              Kept input out (scanFree M b p K κ n free)) := by
  intro κ
  obtain ⟨report,works⟩ := ThreeSumFuture.light_physical_singleton_report 2
  let wrap := ThreeSumFuture.OccupancyAssembly.pipeline 3 1
  obtain ⟨m,b,p,K,cutoff,P,need,T,a,hm,hM,hb,hp,hneed,ha,hmargin,hT,
    enough,hw,hr,hs,hbuild⟩ :=
    ThreeSumFuture.uniform_colored_occupancy_1920279408184 κ wrap report
  have hid : PowerBound (fun n : ℕ => n) 1 := by
    intro d hd
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    calc
      (n:ℝ) = (n:ℝ)^(1:ℝ) := (Real.rpow_one _).symm
      _ ≤ (n:ℝ)^(1+d) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)
  have linear : PowerBound (fun n : ℕ => 300*n) 1 := by
    simpa using (PowerBound.const 300).mul hid
  have timeBound : PowerBound (fun n => T n+300*n+300) a :=
    occupancyBudgetAdd (occupancyBudgetAdd hT (linear.mono_exponent ha))
      ((PowerBound.const 300).mono_exponent (by linarith))
  refine ⟨m,b,p,K,cutoff,0,1,P,need,(fun n => T n+300*n+300),(fun _ => 0),a,
    hm,hM,hb,hp,hneed,by linarith,hmargin,timeBound,
    (PowerBound.const 0).mono_exponent (by norm_num),?_⟩
  dsimp only
  intro inst lim n src free x mem hcut hn hsrc hseg hx c hc initial hrec i hi input hkeep hparams depth hok
  let M := WeightedGlobalCoverScale.outputSize m
  let fields := scanFree M b p K κ n free
  let cp := ColorParameters.parameter hi
  let X := ColorClassLists.classList cp x 0 1
  let Y := ColorClassLists.classList cp x 1 1
  let Z := ColorClassLists.classList cp x 2 (-1)
  have targetsFit : Z.length≤n := ColorClassLists.length_classList_le cp x 2 (-1)
  have bounded (j : Fin Z.length) : |Z.get j|≤((n^κ:ℕ):ℤ) := by
    have hmem : Z.get j ∈ ColorClassLists.classList cp x 2 (-1) := List.get_mem Z j
    obtain ⟨k,_,hk⟩ := (Coloring.mem_negValues x (ColorClassLists.indexColor cp) (Z.get j)).mp
      ((ColorClassLists.mem_negClassList cp x (Z.get j)).mp hmem)
    rw [← hk,abs_neg]
    exact hx k
  obtain ⟨floorW,floorC,floorD⟩ := enough n (n^κ)
  let U := n^κ
  have w5 : 5≤(need n U).word := le_trans (by omega : 5≤5+(U+1)^2) floorW
  have wU : U≤(need n U).word := le_trans (by nlinarith : U≤5+(U+1)^2) floorW
  have wU2 : U*U≤(need n U).word := le_trans (by nlinarith : U*U≤5+(U+1)^2) floorW
  have h5 : (5:ℤ)≤lim.word := (Int.ofNat_le.mpr w5).trans hok.word
  have hU : (U:ℤ)≤lim.word := (Int.ofNat_le.mpr wU).trans hok.word
  have hU2 : (U:ℤ)*(U:ℤ)≤lim.word := by
    simpa only [Nat.cast_mul] using (Int.ofNat_le.mpr wU2).trans hok.word
  have cells : fields+6+1+6*n≤lim.space := by
    have full : fields+6+(need n (n^κ)).cells≤lim.space := hok.cells
    omega
  have dep : depth+1<lim.depth := by have := hok.depth; omega
  have supply := hbuild x mem hcut hn hsrc hseg hx c hc initial hrec i hi input hkeep hparams depth hok
  exact ThreeSumFuture.OccupancyAssembly.binary_pipeline
    (entry:=0) (producer:=3) (report:=1) (store:=2) hw hr hs works
    X Y Z input src n (LightWeightedGlobalGlobalPrelude.params free) fields (fields+6) fields (n^κ) (T n)
    targetsFit bounded dep hok.space h5 hU hU2 cells (by omega) supply
