-- Prove2me | Theorems.hex_00.hex_60.Thm_UpperTheory_V_Af_LocIsotypic_hasFixed
-- name    : UpperTheory.V.Af.LocIsotypic.hasFixed
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T21:00:24.658073+00:00
-- url     : https://prove2.me/theorems/0060aeb5-4541-5679-9f03-8b95df1d1409
-- title:
--   Loc Isotypic: has Fixed
-- statement:
--   The Loc Isotypic construction uses the has Fixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/HasSatOfFixed.lean#L32-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/HasSatOfFixed.lean#L32-L37

import Definitions.hex_9b.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_LocIsotypic
import Definitions.hex_d3.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemCharIdem
import Definitions.hex_aa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSatakeGLOfIsSatVecGL
import Definitions.hex_1a.hex_57.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_HasFixedVector
import Definitions.hex_1d.hex_18.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HasSatOfFixed
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_c3.hex_95.Thm_UpperTheory_Reformulated_B_HasFixedVector_hasFixed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.LFun Formalism.UG
open UpperTheory UpperTheory.V UpperTheory.V.Af
variable {F : Type} [Field F] [NumberField F]

theorem UpperTheory.V.Af.LocIsotypic.hasFixed {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GL (Fin n) (Af F)) V} {w : HeightOneSpectrum (𝓞 F)}
    {σ : SmIrr (GL (Fin n) (w.adicCompletion F))} (h : LocIsotypic ρ w σ)
    {U : Subgroup (GL (Fin n) (w.adicCompletion F))} (hU : IsCompact (U : Set (GL (Fin n) (w.adicCompletion F))))
    (hf : HasFixed (ρ.comp (locGL F n w)) U) : HasFixed σ.ρ U := by sorry
