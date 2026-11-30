-- Prove2me | Theorems.hex_1e.hex_0f.Thm_Formalism_L2_SG_Pf_OrthogonalProjections_glue_inf_orthK_eq_locF
-- name    : Formalism.L2.SG.Pf.OrthogonalProjections.glue_inf_orthK_eq_locF
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:55:16.490605+00:00
-- url     : https://prove2.me/theorems/1e0f935b-f6ca-5558-a6eb-b4162774335d
-- title:
--   Orthogonal Projections: glue inf orth K eq loc F
-- statement:
--   The Orthogonal Projections construction uses the glue inf orth K eq loc F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/DualLeGlue.lean#L111-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/DualLeGlue.lean#L111-L154

import Mathlib
import Definitions.hex_8e.hex_81.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_FormMemOfDual
import Definitions.hex_5f.hex_5f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_DualLeGlue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.OrthogonalProjections
open Formalism.HermitianLattices.Ext.L3 Formalism.L2.SG.Pf.Cnt Formalism.L2.SG.Pf.G6
variable {K F V : Type} [Field K] [NumberField K] [StarRing K] [Field F] [NumberField F]
  [Algebra F K] [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
variable {h : V →ₗ⋆[K] V →ₗ[K] K} {U : Submodule K V} {hc : IsCompl U (orthK h U)}
  {M T Λ Λ₀ : Submodule (𝓞 K) V} {𝔭 : Ideal (𝓞 F)}
  {P : Module.End (𝓞 K) (DiscMod h (orthK h U) T 𝔭)}

theorem Formalism.L2.SG.Pf.OrthogonalProjections.glue_inf_orthK_eq_locF (hG₀ : Good hc M T 𝔭 Λ₀) :
    glue hc T 𝔭 Λ₀ P ⊓ (orthK h U).restrictScalars (𝓞 K) = locF 𝔭 T := by sorry
