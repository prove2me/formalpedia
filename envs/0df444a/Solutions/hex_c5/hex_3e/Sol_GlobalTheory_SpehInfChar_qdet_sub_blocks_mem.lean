-- Prove2me | solution 1 for GlobalTheory.SpehInfChar.qdet_sub_blocks_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T02:49:38.704516+00:00
-- url     : https://prove2.me/submissions/8150db80-31d5-405c-9ff3-6197d0a72d4f

import Mathlib
import Definitions.hex_db.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DiscreteSpectrumResidual_69dbccb7d227a5be
import Definitions.hex_a2.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasInfCharInfCharOfCommute
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_fb.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CommuteCapOfCommuteEop
import Definitions.hex_92.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharExponentOfInfinityType
import Definitions.hex_68.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CapelliDetBlockLeviCongrModUpperBlockIdealStatement
import Definitions.hex_80.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UpperMatrixUnitKillsUnipotentInvariantOnLeviStatement
import Definitions.hex_53.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CapelliDetDiagonalBlockActsByInfinitesimalCharacStatement
import Definitions.hex_1e.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicGLIwasawaDecompositionStandardParabolicStatement
import Definitions.hex_b5.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LieMemCompactFiniteVectorsOfMemStatement
import Definitions.hex_ee.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LieDerivativeInducedTensorFormsStatement
import Definitions.hex_7b.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscreteSpectrumOfResidual
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_be.hex_24.Thm_GlobalTheory_T_capelliDet_block_levi_congr_mod_upperBlockIdeal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec
open GlobalTheory GlobalTheory.SpehInfChar
namespace GlobalTheory.SpehInfChar
theorem _root_.solution : ∀ (A : Type) [Ring A] [Algebra ℂ A] {c N : ℕ} (n : Fin c → ℕ) (h : ∑ i, n i = N)
    (X : Fin N → Fin N → A), Formalism.REAL.GlRel X → ∀ u : ℂ,
    Formalism.REAL.qdet X (u + ((N : ℂ) - 1) / 2) -
              (List.ofFn fun i : Fin c => Formalism.REAL.qdet (fun p q : Fin (n i) => X (stdBlocks n h ⟨i, p⟩) (stdBlocks n h ⟨i, q⟩))
                (u + ((n i : ℂ) - 1) / 2 - (modExp (fun i => Fin (n i)) i : ℂ) / 2)).prod ∈
      Submodule.span ℂ {y : A | ∃ (p q : Fin N) (w : A), blk (stdBlocks n h) p < blk (stdBlocks n h) q ∧ y = X p q * w} :=
  GlobalTheory.T.capelliDet_block_levi_congr_mod_upperBlockIdeal
end GlobalTheory.SpehInfChar
