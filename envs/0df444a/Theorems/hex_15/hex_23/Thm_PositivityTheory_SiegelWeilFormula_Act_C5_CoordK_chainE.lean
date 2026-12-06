-- Prove2me | Theorems.hex_15.hex_23.Thm_PositivityTheory_SiegelWeilFormula_Act_C5_CoordK_chainE
-- name    : PositivityTheory.SiegelWeilFormula.Act.C5.CoordK.chainE
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:56:21.669499+00:00
-- url     : https://prove2.me/theorems/15236a02-d1d4-5f75-84b8-d44f49fdba72
-- title:
--   Coord K: chain E
-- statement:
--   The Coord K construction uses the chain E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/RationalCoordinates/RationalCoordinateCountability/CountableProdSub.lean#L213-L314
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/RationalCoordinates/RationalCoordinateCountability/CountableProdSub.lean#L213-L314

import Definitions.hex_87.hex_d0.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RationalCoordinates_RationalCoordinateCountability_VaddInvBotProd
import Definitions.hex_94.hex_54.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RationalCoordinates_RationalCoordinateCountability_CountableProdSub
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_42.hex_68.Thm_PositivityTheory_SiegelWeilFormula_Act_C4_Bq_NQ_map
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped ENNReal Pointwise
open MeasureTheory
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Act PositivityTheory.SiegelWeilFormula.Act.C5 PositivityTheory.SiegelWeilFormula.Act.C5.CoordK
variable {U N Z N' : Type} [AddCommGroup U] [AddCommGroup N] [AddCommGroup Z] [AddCommGroup N']
  [MeasurableSpace U] [MeasurableSpace N] [MeasurableSpace Z] [MeasurableSpace N']
  [MeasurableAdd₂ U] [MeasurableAdd₂ N] [MeasurableAdd₂ Z] [MeasurableAdd₂ N'] [MeasurableNeg Z] [MeasurableSub₂ Z]
  {νu : Measure U} [SFinite νu] {lam : Measure N} [SFinite lam] [lam.IsAddLeftInvariant]
  {μZ : Measure Z} [SFinite μZ] [μZ.IsAddLeftInvariant] [μZ.IsAddRightInvariant] {lam' : Measure N'} [SFinite lam']
  {ΓN : AddSubgroup N} {ΓZ : AddSubgroup Z} {ΓN' : AddSubgroup N'} [Countable ΓN] [Countable ΓZ] [Countable ΓN']
  {P : N ≃ᵐ (Z × N')} {c : ℝ≥0∞} {𝓖 : Set N} {𝓩 : Set Z} {𝓖' : Set N'} {τ : U × N' → Z}

theorem PositivityTheory.SiegelWeilFormula.Act.C5.CoordK.chainE (hPc : lam.map P = c • (μZ.prod lam')) (hPadd : ∀ a b, P (a + b) = P a + P b)
    (hΓ : ∀ β, β ∈ ΓN ↔ (P β).1 ∈ ΓZ ∧ (P β).2 ∈ ΓN')
    (h𝓖 : IsAddFundamentalDomain ΓN 𝓖 lam) (h𝓩 : IsAddFundamentalDomain ΓZ 𝓩 μZ)
    (h𝓖' : IsAddFundamentalDomain ΓN' 𝓖' lam') (hτ : Measurable τ) (f : U × N → ℝ≥0∞) (H : N' × (U × Z) → ℝ≥0∞)
    (hf : ∀ γ ∈ ΓN, ∀ u β, f (u, γ + β) = f (u, β))
    (hH : ∀ g ∈ ΓZ, ∀ w : N' × (U × Z), H (w.1, (w.2.1, g + w.2.2)) = H w)
    (hfH : ∀ u β, f (u, β) = H ((P β).2, (u, (P β).1 + τ (u, (P β).2)))) :
    ∫⁻ p, f p ∂(νu.prod (lam.restrict 𝓖)) =
      c * ∫⁻ q, H q ∂((lam'.restrict 𝓖').prod (νu.prod (μZ.restrict 𝓩))) := by sorry
