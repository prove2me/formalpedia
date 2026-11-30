-- Prove2me | Theorems.hex_1b.hex_e1.Thm_Formalism_L2_SG_Pf_NcX_LT_LtSplSPf_ev_alg
-- name    : Formalism.L2.SG.Pf.NcX.LT.LtSplSPf.ev_alg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:33:39.295583+00:00
-- url     : https://prove2.me/theorems/1be1c24f-2cab-5ed4-96ae-3bf0429027f4
-- title:
--   Lt Spl SPf: ev alg
-- statement:
--   The Lt Spl SPf construction uses the ev alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcXSplSPf.lean#L97-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcXSplSPf.lean#L97-L98

import Mathlib
import Definitions.hex_35.hex_7c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXSplS
import Definitions.hex_fe.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXSplSPf
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Polynomial
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcX Formalism.L2.SG.Pf.NcX.LT
open Formalism.L2.SG.Pf.NcX.LT.LtSplSPf
variable {F E : Type} [Field F] [Field E] [Algebra F E] {K : Type} [Field K] [Algebra F K]

theorem Formalism.L2.SG.Pf.NcX.LT.LtSplSPf.ev_alg (φ : E →ₐ[F] K) (c : K) : ev φ (algebraMap K (K ⊗[F] E) c) = c := by sorry
