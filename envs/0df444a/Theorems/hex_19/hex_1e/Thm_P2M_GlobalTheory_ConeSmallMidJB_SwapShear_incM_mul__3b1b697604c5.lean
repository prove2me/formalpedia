-- Prove2me | Theorems.hex_19.hex_1e.Thm_P2M_GlobalTheory_ConeSmallMidJB_SwapShear_incM_mul__3b1b697604c5
-- name    : P2M_GlobalTheory_ConeSmallMidJB_SwapShear_incM_mul__3b1b697604c5
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:33:29.977874+00:00
-- url     : https://prove2.me/theorems/191e1f1a-cfd9-5e9e-a852-a996aec7a9f6
-- title:
--   P2 M Global Theory Cone Small Mid JB Swap Shear inc M mul  3b1b697604c5: P2 M Global Theory Cone Small Mid JB Swap Shear inc M mul  3b1b697604c5
-- statement:
--   The P2 M Global Theory Cone Small Mid JB Swap Shear inc M mul  3b1b697604c5 construction uses the P2 M Global Theory Cone Small Mid JB Swap Shear inc M mul  3b1b697604c5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBReducedTripleSecond.lean#L127-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBReducedTripleSecond.lean#L127-L128

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_1c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocUnifSum
import Definitions.hex_6b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCtIntSub
import Definitions.hex_f9.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DisjointLineMid
import Definitions.hex_48.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NeOfReNe
import Definitions.hex_e3.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsShear
import Definitions.hex_c6.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviTorusElementCm
import Definitions.hex_8e.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBReducedTripleSecond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory.ConeSmallMidJB
noncomputable section
open GlobalTheory GlobalTheory.ConeSmallMidJB
open GlobalTheory.ConeSmallMidJB.SwapShear
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem P2M_GlobalTheory_ConeSmallMidJB_SwapShear_incM_mul__3b1b697604c5 {l k n : ℕ} (P : Matrix (Fin l) (Fin k) E) (Q : Matrix (Fin k) (Fin n) E) :
    incM F (P * Q) = incM F P * incM F Q := by sorry

alias «GlobalTheory».«ConeSmallMidJB».«SwapShear».«incM_mul'» := P2M_GlobalTheory_ConeSmallMidJB_SwapShear_incM_mul__3b1b697604c5
