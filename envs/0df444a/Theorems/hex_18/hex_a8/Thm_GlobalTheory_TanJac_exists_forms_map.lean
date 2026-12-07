-- Prove2me | Theorems.hex_18.hex_a8.Thm_GlobalTheory_TanJac_exists_forms_map
-- name    : GlobalTheory.TanJac.exists_forms_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:16:01.249089+00:00
-- url     : https://prove2.me/theorems/18a8dbf4-39da-5e3d-bab0-dd0d8052d147
-- title:
--   Tan Jac: exists forms map
-- statement:
--   The Tan Jac construction uses the exists forms map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetDerivativesDivJacobianIndependent.lean#L40-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetDerivativesDivJacobianIndependent.lean#L40-L73

import Definitions.hex_20.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsKSIffKsRel
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_51.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvRFrMapOfIsReduced
import Definitions.hex_f3.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeSpectrumDualNumberEq
import Definitions.hex_7e.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetDerivativesDivJacobianIndependent
import Theorems.hex_5b.hex_5a.Thm_GlobalTheory_AlgChart_exists_forms_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.CompHS GlobalTheory.TangentOrigin
open GlobalTheory.FlagMod GlobalTheory.TopForm
open GlobalTheory.FlagTan (dimFlag psiSet TIx HIx VIx IsTanFrame IsDef IsVert KSIso kap)
open GlobalTheory.AllWt (exOf)
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TanJac

theorem GlobalTheory.TanJac.exists_forms_map {k A K : Type} [CommRing k] [CommRing A] [Field K] {D : ℕ}
    (α : k →+* A) (ψ : A →+* K) (φ : Fin D → A →+* DualNumber K)
    (hφ : ∀ b x, (φ b x).fst = ψ x) (hc : ∀ b a, (φ b (α a)).snd = 0) :
    ∃ Λ : Forms α D →ₛₗ[ψ] K,
      ∀ f, Λ (dForm α f) = (Matrix.of fun a b => (φ b (f a)).snd).det := by sorry
