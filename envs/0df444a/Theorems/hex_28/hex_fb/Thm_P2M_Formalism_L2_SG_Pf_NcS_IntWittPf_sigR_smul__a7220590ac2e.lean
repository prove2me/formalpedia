-- Prove2me | Theorems.hex_28.hex_fb.Thm_P2M_Formalism_L2_SG_Pf_NcS_IntWittPf_sigR_smul__a7220590ac2e
-- name    : P2M_Formalism_L2_SG_Pf_NcS_IntWittPf_sigR_smul__a7220590ac2e
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:59:51.957119+00:00
-- url     : https://prove2.me/theorems/28fb1398-210f-5efe-ab99-01eab801db46
-- title:
--   P2 M Formalism L2 SG Pf Nc S Int Witt Pf sig R smul  a7220590ac2e: P2 M Formalism L2 SG Pf Nc S Int Witt Pf sig R smul  a7220590ac2e
-- statement:
--   The P2 M Formalism L2 SG Pf Nc S Int Witt Pf sig R smul  a7220590ac2e construction uses the P2 M Formalism L2 SG Pf Nc S Int Witt Pf sig R smul  a7220590ac2e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcSIntWittOEv.lean#L48-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcSIntWittOEv.lean#L48-L53

import Mathlib
import Definitions.hex_b7.hex_70.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSKfOrb
import Definitions.hex_f4.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSIntWittOEv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcS Formalism.L2.SG.Pf.NcS.IntWittPf
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.LocVol NumberField IsDedekindDomain Filter
  Matrix Formalism.L2.SG.Pf.NcS.KfOrbPf
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F))

theorem P2M_Formalism_L2_SG_Pf_NcS_IntWittPf_sigR_smul__a7220590ac2e (σ : E →ₐ[F] E) (c : Fv F v) (x : Fv F v ⊗[F] E) :
    sigR (Fv F v) σ (c • x) = c • sigR (Fv F v) σ x := by sorry

alias «Formalism».«L2».«SG».«Pf».«NcS».«IntWittPf».«sigR_smul'» := P2M_Formalism_L2_SG_Pf_NcS_IntWittPf_sigR_smul__a7220590ac2e
