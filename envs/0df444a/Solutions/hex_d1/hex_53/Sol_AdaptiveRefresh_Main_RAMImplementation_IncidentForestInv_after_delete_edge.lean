-- Prove2me | solution 1 for AdaptiveRefresh.Main.RAMImplementation.IncidentForestInv.after_delete_edge
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-11T22:34:14.063919+00:00
-- url     : https://prove2.me/submissions/3f47598b-8474-48a8-acb2-7916500b4c0d

import Definitions.hex_0f.hex_e9.Def_AdaptiveRefresh_Main_RAMRepairLayout

open AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation

section

namespace AdaptiveRefresh.Main.RAMImplementation

/-- Updating a dense input edge changes exactly its two copies, at the same
leaf offset in the two vertex trees. This is also the deletion invariant. -/
private theorem incidentForestMask_update (G : Graph) (d i : ℕ) (hi : i < G.length)
    (live : ℕ → Bool) (flag : Bool) (hne : G[i].u ≠ G[i].v) :
    let masks := incidentForestMask G d live
    let leaf := 2^d+i
    incidentForestMask G d (Function.update live i flag) =
      Function.update (Function.update masks G[i].u (Function.update (masks G[i].u) leaf flag))
        G[i].v (Function.update (masks G[i].v) leaf flag) := by
  funext u l
  by_cases hl : l = 2^d+i
  · subst l
    by_cases hu : u = G[i].u <;> by_cases hv : u = G[i].v <;>
      simp_all [incidentForestMask,List.getD_eq_getElem?_getD,hi,eq_comm]
  · have off : 2^d ≤ l → l-2^d ≠ i := by omega
    by_cases lb : 2^d ≤ l
    · have noti := off lb
      by_cases hu : u = G[i].u <;> by_cases hv : u = G[i].v <;>
        simp [hu,hv,hl,incidentForestMask,Function.update_of_ne noti,hne,hne.symm]
    · by_cases hu : u = G[i].u <;> by_cases hv : u = G[i].v <;>
        simp [hu,hv,hl,incidentForestMask,lb,hne,hne.symm]

end AdaptiveRefresh.Main.RAMImplementation

end

section

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem heapUpdatePath_le {node x : ℕ} (hx : x ∈ heapUpdatePath node) : x ≤ node := by
  induction node using Nat.strong_induction_on with
  | h n ih =>
    rw [heapUpdatePath] at hx
    split at hx
    · simp at hx
    · rcases List.mem_cons.mp hx with rfl | ht
      · exact le_rfl
      · exact (ih (n/2) (by omega) ht).trans (by omega)

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem ValidActiveTree.of_agree_below {rm rm' : ℕ → ℝ} {base : ℕ} {alive : ℕ → Bool}
    (d node : ℕ) (hv : ValidActiveTree rm base alive d node)
    (hrm : ∀ x < 2 ^ d * (node + 1), rm' (base + x) = rm (base + x)) :
    ValidActiveTree rm' base alive d node := by
  induction d generalizing node with
  | zero =>
    change rm' (base + node) = _
    rw [hrm node (by simp)]; exact hv
  | succ d ih =>
    refine ⟨?_, ih (2 * node) hv.2.1 ?_, ih (2 * node + 1) hv.2.2 ?_⟩
    · change rm' (base + node) = _
      have hn : node < 2 ^ (d + 1) * (node + 1) := by
        have h1 : 1 ≤ 2 ^ (d + 1) := Nat.one_le_pow _ _ (by omega)
        nlinarith
      rw [hrm node hn]; exact hv.1
    · intro x hx
      apply hrm x
      rw [pow_succ']
      calc x < 2 ^ d * (2 * node + 1) := hx
        _ ≤ 2 ^ d * (2 * node + 2) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * 2 ^ d * (node + 1) := by ring
    · intro x hx
      apply hrm x
      rw [pow_succ']
      calc x < 2 ^ d * (2 * node + 1 + 1) := hx
        _ = 2 * 2 ^ d * (node + 1) := by ring

end AdaptiveRefresh.Main.RAMImplementation

end

section

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem vertexTreeBase_separate {arena d u v x y : ℕ} (hne : u ≠ v)
    (hx : x < 2^d*2) (hy : y < 2^d*2) :
    vertexTreeBase arena d u+x ≠ vertexTreeBase arena d v+y := by
  let stride := 2^d*2
  have monotone (i j : ℕ) (h : i < j) : i*stride+stride ≤ j*stride := by
    simpa [Nat.add_mul] using Nat.mul_le_mul_right stride (Nat.succ_le_of_lt h)
  rcases lt_or_gt_of_ne hne with h|h
  · have hm := monotone _ _ h
    unfold vertexTreeBase; dsimp [stride] at hm; omega
  · have hm := monotone _ _ h
    unfold vertexTreeBase; dsimp [stride] at hm; omega

end AdaptiveRefresh.Main.RAMImplementation

end

section

namespace AdaptiveRefresh.Main.RAMImplementation

/-- Deleting an edge deactivates the same leaf at both endpoints. All parent
links stay valid because the deletion only removes active leaves. -/
theorem _root_.solution {G : Graph} {n arena d idx : ℕ}
    {live : ℕ → Bool} {nm : ℕ → ℕ} {rm rm' : ℕ → ℝ}
    (inv : IncidentForestInv n arena d (incidentForestMask G d live) nm rm)
    (hi : idx < G.length) (hne : G[idx].u ≠ G[idx].v) (hidx : idx < 2^d)
    (hu : ValidActiveTree rm' (vertexTreeBase arena d G[idx].u)
      (Function.update (incidentForestMask G d live G[idx].u) (2^d+idx) false) d 1)
    (hv : ValidActiveTree rm' (vertexTreeBase arena d G[idx].v)
      (Function.update (incidentForestMask G d live G[idx].v) (2^d+idx) false) d 1)
    (frame : ∀ a, (∀ y ∈ heapUpdatePath (2^d+idx), a ≠ vertexTreeBase arena d G[idx].u + y) →
      (∀ y ∈ heapUpdatePath (2^d+idx), a ≠ vertexTreeBase arena d G[idx].v + y) → rm' a = rm a) :
    IncidentForestInv n arena d (incidentForestMask G d (Function.update live idx false)) nm rm' := by
  rw [incidentForestMask_update G d idx hi live false hne]
  constructor
  · intro w hw
    by_cases hv' : w = G[idx].v
    · subst w
      simpa using hv
    rw [Function.update_of_ne hv']
    by_cases hu' : w = G[idx].u
    · subst w
      simpa using hu
    rw [Function.update_of_ne hu']
    apply ValidActiveTree.of_agree_below _ _ (inv.tree w hw)
    intro x hx
    apply frame
    · intro y hy
      exact vertexTreeBase_separate hu' hx ((heapUpdatePath_le hy).trans_lt (by omega))
    · intro y hy
      exact vertexTreeBase_separate hv' hx ((heapUpdatePath_le hy).trans_lt (by omega))
  · intro w hw l hlo hhi hact x hx
    apply inv.parents w hw l hlo hhi _ x hx
    by_cases hv' : w = G[idx].v
    · subst w
      by_cases hl : l = 2^d+idx <;> simp_all
    rw [Function.update_of_ne hv'] at hact
    by_cases hu' : w = G[idx].u
    · subst w
      by_cases hl : l = 2^d+idx <;> simp_all
    simpa [hu'] using hact

end AdaptiveRefresh.Main.RAMImplementation

end


