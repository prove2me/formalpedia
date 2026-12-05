-- Prove2me | solution 1 for GlobalTheory.TypeStep.nrm_det_GLint
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:12:35.988001+00:00
-- url     : https://prove2.me/submissions/becd6036-ddd3-4a40-9584-4a2facc246eb

import Mathlib
import Definitions.hex_f6.hex_19.Def_Formalism_LocalToGlobal_Divisibility_QLocTied
import Definitions.hex_03.hex_44.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HostPins
import Definitions.hex_27.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsUnrM
import Definitions.hex_60.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsNrm
import Definitions.hex_b9.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAddHaarCompletionIntegralMatricesVolOne
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_39.hex_34.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenIsCompactParahoricGLCompletionStatement
import Definitions.hex_c9.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockUpperTriangularGLMulDetInvStatement
import Definitions.hex_72.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ParahoricTypeRCMulInvMemStatement
import Definitions.hex_a2.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ParahoricCharacterMulOfTameStatement
import Definitions.hex_45.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTypeDimensionAndLocalIntegralsDegreeOne
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_TypeStep_det_mem_of_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DoubleCosetMeasures Formalism.L2.Host Formalism.L2.DIV Formalism.L2.DIV.QLoc GlobalTheory.Mem.HD
noncomputable section
open GlobalTheory GlobalTheory.TypeStep
variable {L : Type} [Field L] [NumberField L]
theorem solution {P : HeightOneSpectrum (𝓞 L)} {nrm : AbsoluteValue (P.adicCompletion L) ℝ} (hn : IsNrm P nrm)
    {n : ℕ} {m : GL (Fin n) (P.adicCompletion L)} (hm : m ∈ GLint (OP P) n) :
    nrm (m : Matrix (Fin n) (Fin n) (P.adicCompletion L)).det = 1 := by
  have h1 : Valued.v (m : Matrix (Fin n) (Fin n) (P.adicCompletion L)).det ≤ 1 := det_mem_of_int hm.1
  have h2 : Valued.v ((m⁻¹ : GL (Fin n) (P.adicCompletion L)) : Matrix (Fin n) (Fin n) (P.adicCompletion L)).det ≤ 1 :=
    det_mem_of_int hm.2
  have e : ((m⁻¹ : GL (Fin n) (P.adicCompletion L)) : Matrix (Fin n) (Fin n) (P.adicCompletion L)).det =
      ((m : Matrix (Fin n) (Fin n) (P.adicCompletion L)).det)⁻¹ := by
    rw [Matrix.coe_units_inv, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  rw [e, map_inv₀] at h2
  have h0 : Valued.v (m : Matrix (Fin n) (Fin n) (P.adicCompletion L)).det ≠ 0 := by
    simp [m.det_ne_zero]
  have hv : Valued.v (m : Matrix (Fin n) (Fin n) (P.adicCompletion L)).det = 1 :=
    le_antisymm h1 (by
      by_contra hc
      push_neg at hc
      have := one_lt_inv_iff₀.2 ⟨zero_lt_iff.2 h0, hc⟩
      exact absurd h2 (not_le.2 this))
  exact (hn (Units.mk0 _ m.det_ne_zero)).1 hv
