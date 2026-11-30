-- Prove2me | Theorems.hex_40.hex_be.Thm_Formalism_L2_G_Cmp_frames_tr
-- name    : Formalism.L2.G.Cmp.frames_tr
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:03:19.985058+00:00
-- url     : https://prove2.me/theorems/40be954c-a457-5998-ab80-f85f1d3c04b5
-- title:
--   Cmp: frames tr
-- statement:
--   The Cmp construction uses the frames tr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/ValUniqOf.lean#L14-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/ValUniqOf.lean#L14-L25

import Definitions.hex_c9.hex_15.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_CmpLApply
import Definitions.hex_f7.hex_d3.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ValUniqOf
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
open Formalism.MainNotions.G Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
  {Tau : Type} [Fintype Tau] {LL : Type} [Field LL] {p : ℕ}

theorem Formalism.L2.G.Cmp.frames_tr (emb : Tau → E →+* ℂ) (hc : ∀ τ x, emb τ (σ x) = starRingEnd ℂ (emb τ x)) (γ : GL (Fin n) E)
    (hγ : γ ∈ UJ (σ : E →+* E) J) (z : Frames (gramC J emb)) : ∃ z' : Frames (gramC J emb), IsTr (atInf emb γ) z' z := by sorry
