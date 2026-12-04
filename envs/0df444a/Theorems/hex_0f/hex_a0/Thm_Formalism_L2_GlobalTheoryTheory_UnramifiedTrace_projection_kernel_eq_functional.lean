-- Prove2me | Theorems.hex_0f.hex_a0.Thm_Formalism_L2_GlobalTheoryTheory_UnramifiedTrace_projection_kernel_eq_functional
-- name    : Formalism.L2.GlobalTheoryTheory.UnramifiedTrace.projection_kernel_eq_functional
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:05:27.13679+00:00
-- url     : https://prove2.me/theorems/0fa0e14d-00ba-5ac6-be1a-e0cbb6d1e169
-- title:
--   Unramified Trace: projection kernel eq functional
-- statement:
--   The Unramified Trace construction uses the projection kernel eq functional property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/UnramifiedTrace/ProjectionKernelEqFunctional.lean#L16-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/UnramifiedTrace/ProjectionKernelEqFunctional.lean#L16-L37

import Definitions.hex_54.hex_66.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_DUPt0FOfVals
import Definitions.hex_a2.hex_1b.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_NatSmulInv
import Definitions.hex_46.hex_92.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedDiagonal_DiaFun
import Definitions.hex_ec.hex_e8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CrossDiagonalMatching_DualSigmaApply
import Definitions.hex_40.hex_c0.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_ProjectionKernelEqFunctional
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.UnramifiedTrace
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0 NumberField IsDedekindDomain Matrix
  Formalism.UG
open scoped TensorProduct Classical
variable {D : D7} {u : D.what₂.Word}

theorem Formalism.L2.GlobalTheoryTheory.UnramifiedTrace.projection_kernel_eq_functional (T : Forms0 D u) (v : (D.mem u).A.vT) (c : (D.mem u).C.cls 0)
    (y : ↥(Ld D u 0 (Nat.zero_le _) c))
    (hy : (((D.mem u).A.T : ℕ) : 𝓞 D.host.E) • y.1 ∈ Lk T.atT 0 (Nat.zero_le _) v c) :
    T.lv0.prk v c ⟨_, hy⟩ = (D.fm u).fv 0 v c (T.lv0.pr v c y) • (D.fm u).te 0 v c := by sorry
