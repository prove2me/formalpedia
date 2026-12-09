-- Prove2me | Theorems.hex_19.hex_d3.Thm_P2M_Formalism_L2_SG_Pf_ZsVolFib_uu__eq_d13c20a19e9c
-- name    : P2M_Formalism_L2_SG_Pf_ZsVolFib_uu__eq_d13c20a19e9c
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-09T18:22:55.880029+00:00
-- url     : https://prove2.me/theorems/19d3fcb2-8338-575d-9a77-be35685657c5
-- title:
--   P2 M Formalism L2 SG Pf Zs Vol Fib uu  eq d13c20a19e9c: P2 M Formalism L2 SG Pf Zs Vol Fib uu  eq d13c20a19e9c
-- statement:
--   The P2 M Formalism L2 SG Pf Zs Vol Fib uu  eq d13c20a19e9c construction uses the P2 M Formalism L2 SG Pf Zs Vol Fib uu  eq d13c20a19e9c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FibMpr.lean#L23-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FibMpr.lean#L23-L46

import Definitions.hex_53.hex_8c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MemOrthOf
import Definitions.hex_ab.hex_f5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FibMpr
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ZsVolFib
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.PairVal
  Formalism.L2.SG.Pf.ZsVolAct Matrix
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} (u u' : D.what₂.Word) (F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u))
  (what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V))

theorem P2M_Formalism_L2_SG_Pf_ZsVolFib_uu__eq_d13c20a19e9c (Z a₁ a₂ V₁ V₂ uu' : MatR D) (hZ : IsUnit Z.det) (ha₁ : IsUnit a₁.det)
    (hV₁ : IsUnit V₁.det) (hV₂ : IsUnit V₂.det)
    (h₁ : a₁ * Z * V₁ = Z) (h₂ : a₂ * Z * V₂ = Z) (hc : a₁⁻¹ * a₂ * Z * uu' = Z) : uu' * V₁ = V₂ := by sorry

alias «Formalism».«L2».«SG».«Pf».«ZsVolFib».«uu'_eq» := P2M_Formalism_L2_SG_Pf_ZsVolFib_uu__eq_d13c20a19e9c
