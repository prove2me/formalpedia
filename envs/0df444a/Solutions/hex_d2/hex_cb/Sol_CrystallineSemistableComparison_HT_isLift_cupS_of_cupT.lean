-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.isLift_cupS_of_cupT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T08:22:37.983488+00:00
-- url     : https://prove2.me/submissions/cab81e98-03d7-4b27-9b9f-9f749fb61c2d

import Mathlib
import Definitions.hex_d9.hex_18.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_IsFirstChernClassInFamily
import Definitions.hex_55.hex_30.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_EtDefs
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_a9.hex_1a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_IsLiftOneSOfLevEqOne
import Theorems.hex_d9.hex_97.Thm_CrystallineSemistableComparison_HT_comp_cup
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_d0.hex_dd.Thm_CrystallineSemistableComparison_HT_subMor_cup
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_5e.hex_b5.Thm_CrystallineSemistableComparison_HT_tMor_cup
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

/- Private copy of P2M_CrystallineSemistableComparison_HT__F_cup_e0121e289477 with its own proof. -/
section
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers GroundTheory.PAdicHodge Formalism.Per6
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
open CH PAlg
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
variable {O : Type} [CommRing O] (F : B.Fn O) (κ : O →+* OC l)
namespace CrystallineSemistableComparison.HT
private theorem _root_.CrystallineSemistableComparison.HT.βF_cup (n : ℕ) {r r' s : ℕ} (e : r + r' = s) {p q k : ℕ} (h : p + q = k)
    (x : H (B.pdS (B.Lc F κ false n) ((base l).cris n) r).fn p) (y : H (B.pdS (B.Lc F κ false n) ((base l).cris n) r').fn q) :
    (βMorF F κ s n).pull k ((pdPair (B.Lc F κ false n) ((base l).cris n) e).cup h x y) =
      (ttPair (F.pt κ) n e).cup h ((βMorF F κ r n).pull p x) ((βMorF F κ r' n).pull q y) :=
  subMor_cup (A := B.OcA F κ false n) (A' := AcrEl (F.pt κ) n) (B.βMor F κ false n) (fun _ _ _ => rfl) _ _ _ _ _ h x y
end CrystallineSemistableComparison.HT
end
end

/- Private copy of CrystallineSemistableComparison.HT.cup_gen with its own proof. -/
section
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers GroundTheory.PAdicHodge Formalism.Per6
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
open CH PAlg
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace CrystallineSemistableComparison.HT
private theorem _root_.CrystallineSemistableComparison.HT.cup_gen (ht : TFil l) {O : Type} [CommRing O] (F : B.Fn O) (κ : O →+* OC l) (n : ℕ) {r r' s i j : ℕ} (e : r + r' = s)
    (x : H (B.pdS (B.Lc F κ false n) ((base l).cris n) r).fn i) (y : H (B.pdS (B.Lc F κ false n) ((base l).cris n) r').fn j)
    (a : MH (F.pt κ) n i) (b : MH (F.pt κ) n j) (w : MH (F.pt κ) n (i + j))
    (hw : w = (mulP (AcrEl (F.pt κ) n)).cup rfl a b)
    (hx : (βMorF F κ r n).pull i x = (tMor ht (F.pt κ) r n).pull i a)
    (hy : (βMorF F κ r' n).pull j y = (tMor ht (F.pt κ) r' n).pull j b) :
    (βMorF F κ s n).pull (i + j) ((pdPair (B.Lc F κ false n) ((base l).cris n) e).cup rfl x y) =
      (tMor ht (F.pt κ) s n).pull (i + j) w :=
  ((βF_cup F κ n e rfl x y).trans (congrArg₂ ((ttPair (F.pt κ) n e).cup rfl) hx hy)).trans
    ((tMor_cup ht (F.pt κ) n e rfl a b).symm.trans (congrArg ((tMor ht (F.pt κ) s n).pull (i + j)) hw.symm))
end CrystallineSemistableComparison.HT
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers GroundTheory.PAdicHodge Formalism.Per6
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
open CH PAlg
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
variable (ht : TFil l) {e : E.EtFam l K}
namespace CrystallineSemistableComparison.HT
theorem _root_.solution (he : EtP e) : ∀ {M : Model l K} {r r' s i j : ℕ} (h : r + r' = s) {v : M.T i} {v' : M.T j} {w : M.T (i + j)}
    {x : Fam M r i} {x' : Fam M r' j}, M.CupT v v' w → IsLift ht e r v x → IsLift ht e r' v' x' → IsLift ht e s w (cupS h x x') :=
  fun {M _ _ _ i j} h {v v' w x x'} hw hx hx' => ⟨comp_cup h hx.1 hx'.1, fun n =>
    cup_gen ht (B.schFn M.p) (okToOC l K) n h (x n) (x' n) (e M n i (v.lev n)) (e M n j (v'.lev n)) (e M n (i + j) (w.lev n))
      ((congrArg (e M n (i + j)) (hw n)).trans (he.good.cup M n i j (v.lev n) (v'.lev n))) (hx.2 n) (hx'.2 n)⟩
end CrystallineSemistableComparison.HT
set_option allowUnsafeReducibility true in
attribute [local instance_reducible] solution
