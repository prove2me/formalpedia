-- Prove2me | Theorems.hex_22.hex_c2.Thm_GlobalTheory_UnipFlagCore_nsub_cocompact
-- name    : GlobalTheory.UnipFlagCore.nsub_cocompact
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:14:10.474229+00:00
-- url     : https://prove2.me/theorems/22c28e97-d9da-587c-80b8-dcd851f1ca33
-- title:
--   Unip Flag Core: nsub cocompact
-- statement:
--   The Unip Flag Core construction uses the nsub cocompact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NsubCocompact.lean#L51-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NsubCocompact.lean#L51-L79

import Mathlib
import Definitions.hex_a8.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_Measures
import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CocompactOfMemIffAdelic
import Definitions.hex_09.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NsubCocompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnipFlagCore
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Matrix
open scoped TensorProduct ENNReal

theorem GlobalTheory.UnipFlagCore.nsub_cocompact : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E),
    IsCMExt F E σ → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J → ∀ (r : ℕ) (P : Frame E n r) (T : F),
    P.IsStd σ J T → ∃ K : Set (Nsub (AF F) σ J P), IsCompact K ∧
      ∀ m : Nsub (AF F) σ J P, ∃ γ ∈ ratOf (K := Nsub (AF F) σ J P), ∃ k ∈ K, m = γ * k := by sorry
