-- Prove2me | Theorems.hex_45.hex_ad.Thm_GlobalTheory_LocM_LatNorm_tanEv_incl_sum
-- name    : GlobalTheory.LocM.LatNorm.tanEv_incl_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:38:53.527166+00:00
-- url     : https://prove2.me/theorems/45ad4708-afd2-5d2f-9d51-8c1d79d1f3d1
-- title:
--   Lat Norm: tan Ev incl sum
-- statement:
--   The Lat Norm construction uses the tan Ev incl sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LatticeStepFrameFiber.lean#L48-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LatticeStepFrameFiber.lean#L48-L58

import Mathlib
import Definitions.hex_51.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsPrincipalMapDifferent
import Definitions.hex_48.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasDROfAllStepsHold
import Definitions.hex_76.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepHoldsLocalTangentFrames
import Definitions.hex_d9.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsMapUnique
import Definitions.hex_4c.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepAt
import Definitions.hex_b1.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeStepFrameFiber
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.LatNorm
open GlobalTheory.Twist (resM app_resM)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}

theorem GlobalTheory.LocM.LatNorm.tanEv_incl_sum {B : Mdl Y i₀} (L : Lat B) {k : Type} [CommRing k] {x : Sp k ⟶ B.X}
    {v : Sp (DualNumber k) ⟶ B.t.G.left} (hv : IsTanAtG B.t x v) {O : B.X.Opens} (hO : ⊤ ≤ x ⁻¹ᵁ O) {n : ℕ}
    (c : Fin n → Γ(B.X, O)) (s : Fin n → Γ(L.N.toMod, O)) :
    tanEv B.t hv hO (L.N.incl.app O (∑ i, c i • s i)) =
      ∑ i, (Scheme.ΓSpecIso (.of k)).hom (x.appLE O ⊤ hO (c i)) * tanEv B.t hv hO (L.N.incl.app O (s i)) := by sorry
