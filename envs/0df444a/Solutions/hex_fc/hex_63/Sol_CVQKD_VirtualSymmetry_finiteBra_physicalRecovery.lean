-- Prove2me | solution 1 for CVQKD.VirtualSymmetry.finiteBra_physicalRecovery
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:15:04.195418+00:00
-- url     : https://prove2.me/submissions/5c1bf5d7-0198-440e-88e3-755f59378d5c

import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_62.hex_68.Def_CVQKD_Heterodyne_Density
import Definitions.hex_24.hex_18.Def_CVQKD_Heterodyne_Density_GaussExt
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_fb.hex_93.Def_CVQKD_Purification_EveCutoff
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_c8.hex_ce.Def_CVQKD_Purification_FiniteEnsemble
import Definitions.hex_c9.hex_36.Def_CVQKD_Purification_Flagged
import Definitions.hex_52.hex_6f.Def_CVQKD_Purification_FullCopyTensor
import Definitions.hex_73.hex_fd.Def_CVQKD_Purification_OccupationCutoff
import Definitions.hex_a9.hex_32.Def_CVQKD_Purification_PhysicalFlagProperties
import Definitions.hex_00.hex_f9.Def_CVQKD_Purification_PhysicalRecovery
import Definitions.hex_eb.hex_5c.Def_CVQKD_Purification_PhysicalRecoveryDefinitions
import Definitions.hex_89.hex_a1.Def_CVQKD_Purification_Vectorization
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_a4.hex_eb.Def_CVQKD_TraceClass_Choi
import Definitions.hex_ec.hex_3e.Def_CVQKD_TraceClass_Finite
import Definitions.hex_4c.hex_3b.Def_CVQKD_TraceClass_MatrixInterface
import Definitions.hex_f8.hex_06.Def_CVQKD_TraceClass_OutputAction
import Definitions.hex_64.hex_26.Def_CVQKD_TraceClass_PartialTrace
import Definitions.hex_0c.hex_da.Def_CVQKD_TraceClass_Sandwich
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks
import Definitions.hex_73.hex_75.Def_CVQKD_TraceClass_TraceNormBlocks_GaussExt
import Definitions.hex_7e.hex_7a.Def_CVQKD_VirtualSymmetry_Compression
import Definitions.hex_2d.hex_c3.Def_CVQKD_VirtualSymmetry_MeasuredFiniteBra
import Definitions.hex_ec.hex_85.Def_CVQKD_VirtualSymmetry_MeasuredRecovery
import Definitions.hex_d5.hex_f4.Def_CVQKD_VirtualSymmetry_MeasuredRecovery_GaussExt
import Theorems.hex_c0.hex_bb.Thm_CVQKD_VirtualSymmetry_finiteBra_amplification
import Theorems.hex_9b.hex_a9.Thm_CVQKD_VirtualSymmetry_matrixEquiv_finiteContraction_vecRankOne

noncomputable section

/-! The actual ordinary optical measurement intertwines the fixed copy
compression and the constructed physical recovery channel. The untruncated
physical-to-Eve equivalence is used throughout; only the canonical state is
proved to lie in the finite copy image. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder Classical
open CVQKD
open CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Purification CVQKD.Fock CVQKD.Heterodyne CVQKD.Invariant CVQKD.Operator ContinuousLinearMap
variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem solution (n K : ℕ)
    (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive)
    (e0 : E) (he0 : ‖e0‖ = 1) (x : ABIndex n K → ℂ) :
    physicalRecovery n K ρ e0
      (rankOneTC (contractedVector x (canonicalMatrix (physicalTwirl n K (inputMarginal n K ρ))))
        (contractedVector x (canonicalMatrix (physicalTwirl n K (inputMarginal n K ρ))))) =
      crossMap (finiteBra x) (finiteBra x) (finiteFlagged n K (compressEve K ρ)) := by
  rw [← matrixEquiv_finiteContraction_vecRankOne]
  change ((physicalRecovery n K ρ e0).comp matrixEquiv.toLinearMap) _ = _
  rw [physicalRecovery_matrix, ← finiteBra_amplification]
  have hrec := (flaggedRecovery_spec n K (compressEve K ρ)
    (compressEve_positive K ρ hρ) e0 he0).2.2.2
  exact congrArg (crossMap (finiteBra x) (finiteBra x)) hrec
