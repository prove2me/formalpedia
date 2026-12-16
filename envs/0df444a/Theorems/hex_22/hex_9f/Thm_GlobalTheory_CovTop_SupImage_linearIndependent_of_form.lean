-- Prove2me | Theorems.hex_22.hex_9f.Thm_GlobalTheory_CovTop_SupImage_linearIndependent_of_form
-- name    : GlobalTheory.CovTop.SupImage.linearIndependent_of_form
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T16:39:44.861556+00:00
-- url     : https://prove2.me/theorems/229f2100-9775-5c73-9a76-44703dcd096a
-- title:
--   Sup Image: linear Independent of form
-- statement:
--   The Sup Image construction uses the linear Independent of form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSemilinearEmbSupLatticeOntoRealisation.lean#L18-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSemilinearEmbSupLatticeOntoRealisation.lean#L18-L35

import Mathlib
import Definitions.hex_4f.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuoIff
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_fd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HtValOnSubset
import Definitions.hex_46.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifOfSpaceEq
import Definitions.hex_97.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MulSmulIdemMem
import Definitions.hex_06.hex_16.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMassSum
import Definitions.hex_e7.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSemilinearEmbSupLatticeOntoRealisation
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_83.hex_4f.Thm_GlobalTheory_LamTie_IsLam_range
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2 Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR.Links ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.BigTop GlobalTheory.CovTop
open scoped TensorProduct
open GlobalTheory GlobalTheory.CovTop GlobalTheory.CovTop.SupImage

theorem GlobalTheory.CovTop.SupImage.linearIndependent_of_form {K L V : Type} [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V] [Module L V]
    [IsScalarTower K L V] {S : Submodule K V} {n : ℕ} {b : Fin n → V} (hK : LinearIndependent K b)
    (hS : Submodule.span K (Set.range b) = S) (hL : LinearIndependent L b) {ι : Type} {c : ι → S}
    (hc : LinearIndependent K c) : LinearIndependent L fun k => (c k : V) := by sorry
