-- Prove2me | solution 1 for CrystallineSemistableComparison.AdicCoh.isSys
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:29:37.285039+00:00
-- url     : https://prove2.me/submissions/c58acf1e-ab9b-4ddf-93fb-2787e8503d65

import Mathlib
import Definitions.hex_15.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_EtSide
import Definitions.hex_24.hex_6e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_PowNsmulEqZero
import Definitions.hex_b8.hex_ba.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_CupCastRight
import Theorems.hex_fc.hex_2e.Thm_CrystallineSemistableComparison_AdicCoh_neZero_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open CrystallineSemistableComparison CrystallineSemistableComparison.AdicCoh
variable (l : ℕ) [Fact l.Prime]
namespace CrystallineSemistableComparison.AdicCoh
theorem _root_.solution (hI : ZIn) (X : Scheme.{0}) (hX : IsUnit (l : Γ(X, ⊤))) (n i : ℤ)
    (hfin : ∀ k, Finite (Ht (l ^ k) (sch.obj X) n i)) :
    Adic.IsSys l (fun k => HtL l k (sch.obj X) n i) (fun m m' => red (l ^ m) (l ^ m') (sch.obj X) n i) where
  smul k r x := HtL.smul_eq l k k le_rfl _ n i r x
  id m x := by
    have := neZero_pow l m
    exact (hI.a11 (l ^ m) (l ^ m) dvd_rfl (sch.obj X)).2.2.1 n i x
  trans m m' p x h1 h2 := by
    have := neZero_pow l m
    exact (hI.a11 (l ^ m) (l ^ m') (pow_dvd_pow l h2) (sch.obj X)).2.2.2 (l ^ p) (pow_dvd_pow l h1) n i x
  bock a b z h := hI.bock l a b X hX n i z h
  fin k := hfin k
end CrystallineSemistableComparison.AdicCoh
