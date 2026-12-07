-- Prove2me | Theorems.hex_2c.hex_68.Thm_GlobalTheory_TrueGeo_HtIndep_lg_act
-- name    : GlobalTheory.TrueGeo.HtIndep.lg_act
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T18:48:14.059265+00:00
-- url     : https://prove2.me/theorems/2c680077-feeb-5081-981d-6d02aaebd86b
-- title:
--   Ht Indep: lg act
-- statement:
--   The Ht Indep construction uses the lg act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValAtSpMapComp.lean#L80-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValAtSpMapComp.lean#L80-L109

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_33.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClosedPointGeometricFibresFinite
import Definitions.hex_fd.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuativeExtensionPoint
import Definitions.hex_cf.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinitePlacesLgNeZero
import Definitions.hex_6b.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValAtSpMapComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo Formalism.BasicNotions
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.HtIndep
variable {F : Type} [Field F] [NumberField F] {Y : Var F}
variable {C : CxSt F} {A : Adl C Y} {M : TrueGeo.Model Y} {L : HermLB M.p} {k : ℕ+}
  {cf : HeightOneSpectrum (𝓞 F) → ℝ}

theorem GlobalTheory.TrueGeo.HtIndep.lg_act (hI : A.Induced M L k cf) {v : HeightOneSpectrum (𝓞 F)} (e e' : Ext v)
    (g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (hg : ∀ x, e'.w x = e.w (g x)) (y : AlgPt Y) :
    A.lg v e (act g y) = A.lg v e' y := by sorry
