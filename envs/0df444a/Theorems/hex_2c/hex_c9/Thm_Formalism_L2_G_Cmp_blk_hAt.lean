-- Prove2me | Theorems.hex_2c.hex_c9.Thm_Formalism_L2_G_Cmp_blk_hAt
-- name    : Formalism.L2.G.Cmp.blk_hAt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T05:28:41.574288+00:00
-- url     : https://prove2.me/theorems/2cc991ec-e56b-5340-bb90-daca5fa7c9f7
-- title:
--   Cmp: blk h At
-- statement:
--   The Cmp construction uses the blk h At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/CastGLSymmBc.lean#L88-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/CastGLSymmBc.lean#L88-L115

import Definitions.hex_2a.hex_37.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ValRat
import Definitions.hex_cb.hex_33.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_CastGLSymmBc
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
  {Tau : Type} [Fintype Tau] {LL : Type} [Field LL] {p : ℕ} {G : GAtP p}

theorem Formalism.L2.G.Cmp.blk_hAt (A : LocAt F E n G) (tE : Tau → E →+* LL) (pos : (Σ v : Fin G.P.nV, Fin (G.P.n' v)) ≃ Tau)
    (emb : Tau → E →+* ℂ) (embLL : LL →+* ℂ) (htE : ∀ τ x, embLL (tE τ x) = emb τ x)
    (γ : GL (Fin n) E) (hU : cT (σ : E →+* E) (A.B⁻¹ * γ * A.B).1 * (A.B⁻¹ * γ * A.B).1 = 1)
    (v : Fin G.P.nV) (s : Fin (G.P.n' v)) :
    Matrix.GeneralLinearGroup.map embLL (blkLL A σ tE pos γ v s) =
      hAt G.P A.rk pos (atInfGL emb A.B⁻¹) (atInfGL emb γ) v s := by sorry
