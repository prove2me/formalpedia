-- Prove2me | Theorems.hex_00.hex_15.Thm_GlobalTheory_PfBCI_split_component
-- name    : GlobalTheory.PfBCI.split_component
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T17:48:19.870431+00:00
-- url     : https://prove2.me/theorems/00157625-6ade-582b-8100-699ebc40fda3
-- title:
--   Pf BCI: split component
-- statement:
--   The Pf BCI construction uses the split component property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/IsobaricBaseChange/SplitS.lean#L15-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/IsobaricBaseChange/SplitS.lean#L15-L21

import Mathlib
import Definitions.hex_f1.hex_97.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeIsobaric_6c52b95f2f54e44b
import Definitions.hex_f8.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpehShapeIffOfDiscreteSpectrum
import Definitions.hex_69.hex_df.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_AtPlace
import Definitions.hex_29.hex_10.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_SplitS
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC
open GlobalTheory GlobalTheory.PfBCI
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem GlobalTheory.PfBCI.split_component {π : Submodule ℂ (UA E n → ℂ)} {c : ℕ} {N : Fin c → ℕ} (h : ∑ i, N i = n)
    (σ : ∀ i (w : HeightOneSpectrum (𝓞 E)), SmIrr (GL (Fin (N i)) (w.adicCompletion E)))
    {w : HeightOneSpectrum (𝓞 E)} (hs : IsSplitAt w) (P : SmIrr (GL (Fin n) (w.adicCompletion E)))
    (hsub : GlobalTheory.SmGL.IsSubquotient P.ρ (locProd h w (σ · w)))
    (hsph : IsUnramU π w → GlobalTheory.LGrp.IsSpherical P.ρ (GlobalTheory.LFun.KGL w n))
    (hc : IsCompAlong π (locU n w) ((cLoc w).comp (locU n w).subtype) P.ρ) : AtPlace π h σ w P := by sorry
