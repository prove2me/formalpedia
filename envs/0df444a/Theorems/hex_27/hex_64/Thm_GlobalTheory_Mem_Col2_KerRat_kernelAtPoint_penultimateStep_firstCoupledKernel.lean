-- Prove2me | Theorems.hex_27.hex_64.Thm_GlobalTheory_Mem_Col2_KerRat_kernelAtPoint_penultimateStep_firstCoupledKernel
-- name    : GlobalTheory.Mem.Col2.KerRat.kernelAtPoint_penultimateStep_firstCoupledKernel
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:12:03.817354+00:00
-- url     : https://prove2.me/theorems/276437a5-359d-5813-a324-dea055cb755b
-- title:
--   Ker Rat: kernel At Point penultimate Step first Coupled Kernel
-- statement:
--   The Ker Rat construction uses the kernel At Point penultimate Step first Coupled Kernel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/KernelAtPointPenultimateStepFirstCoupledKernel.lean#L89-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/KernelAtPointPenultimateStepFirstCoupledKernel.lean#L89-L97

import Mathlib
import Definitions.hex_eb.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLowerEmbF
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_86.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RightTranslationActionApply
import Definitions.hex_5a.hex_27.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SumFibreEqSumOrbits
import Definitions.hex_0f.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EmbFColZeroMemMram
import Definitions.hex_30.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TilLatticesOfLevel
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_2f.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KernelAtPointPenultimateStepFirstCoupledKernel
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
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
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.KerRat
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms Formalism.L2.Ker GlobalTheory.Mem.Col2 GlobalTheory.TopStep GlobalTheory.GO
open GlobalTheory.LvT.Built (kAt)
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)} {L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))}
  (A : Amb X) {G : ChGlob X R.m} {m2 : ℕ} (u : Pr.Word)

theorem GlobalTheory.Mem.Col2.KerRat.kernelAtPoint_penultimateStep_firstCoupledKernel (hL : L.Ok Ch sel mu cst G m2) (al : L.β m2) (b' : Idx sel mu L (m2 + 1))
    (p : PtAt R sel mu cst u m2) (p' : PtAt R sel mu cst u (m2 + 1)) :
    kAt W Ch sel mu cst L A u m2 (Idx.of al (by have := hL.hm; omega)) b' p p' =
      cp1K W Ch sel mu cst L (chTh W Ch sel mu cst A u m2) al p.1.1 p'.1.1 p'.1.2 := by sorry
