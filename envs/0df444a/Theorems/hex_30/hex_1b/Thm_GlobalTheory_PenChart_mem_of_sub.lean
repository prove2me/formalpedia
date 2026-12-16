-- Prove2me | Theorems.hex_30.hex_1b.Thm_GlobalTheory_PenChart_mem_of_sub
-- name    : GlobalTheory.PenChart.mem_of_sub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T19:10:35.292519+00:00
-- url     : https://prove2.me/theorems/301bbb0a-19bd-5850-aeb3-8b2ad034a30c
-- title:
--   Pen Chart: mem of sub
-- statement:
--   The Pen Chart construction uses the mem of sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemCosetInOfRes.lean#L86-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemCosetInOfRes.lean#L86-L91

import Mathlib
import Definitions.hex_28.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_XiEqXiOffMul
import Definitions.hex_2c.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ReferenceTupleOffPrimesEmpty
import Definitions.hex_2e.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LatEqOfCarries
import Definitions.hex_fd.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PsiAtTransport
import Definitions.hex_b9.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FrsFBaseEqSelf
import Definitions.hex_bf.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CouplingCosetInFramesPreimageUnderLift
import Definitions.hex_95.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMemberStepCharts
import Definitions.hex_58.hex_59.Def_Formalism_LocalToGlobal_Columns_FixEColLevSym
import Definitions.hex_d0.hex_de.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerEquivFr
import Definitions.hex_d1.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemCosetInOfRes
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PenChart
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem GlobalTheory.Mem.Col2
open scoped Classical
variable {X : Fields} {Pr : Primes X} {R : Ranks}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)} {u : Pr.Word} {j : ℕ}

theorem GlobalTheory.PenChart.mem_of_sub {p : PtAt R sel mu cst u j} {P : rowSG Pr sel mu} {z z' : Sp X.E (R.N j)} (hz : z ∈ cosetIn p P)
    (h : ((qOf P.1 : X.E) ^ (if P.1 ∈ Pr.vGs then 0 else cst.M))⁻¹ • (z' - z) ∈ stdAt X.E (R.N j) P.1) : z' ∈ cosetIn p P := by sorry
