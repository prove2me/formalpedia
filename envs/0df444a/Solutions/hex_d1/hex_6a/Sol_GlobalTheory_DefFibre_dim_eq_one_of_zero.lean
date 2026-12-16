-- Prove2me | solution 1 for GlobalTheory.DefFibre.dim_eq_one_of_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T17:30:38.318552+00:00
-- url     : https://prove2.me/submissions/a319a771-1359-4f42-8a88-c753defb80dc

import Mathlib
import Definitions.hex_f4.hex_31.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EigLatLe
import Definitions.hex_ca.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftLaSpec
import Definitions.hex_79.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyDefiniteRationalPointDataComponentStatement
import Definitions.hex_85.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInjectiveDualWeylTensorCuspFormsRationalPoStatement
import Definitions.hex_23.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCoordinatesFormsAndFibreNormBoundStatement
import Definitions.hex_89.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeDualDetLieEqNegFlatSectionDegreeStatement
import Definitions.hex_cb.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLineDegreeGeHalfDetLieDefinitePointStatement
import Definitions.hex_90.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreActionPreservesAdelicMatricesStatement
import Definitions.hex_32.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SlopeDualWeylFibreLatticeGeStatement
import Definitions.hex_9e.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLatticeLatticeOfLocalMatrixFamilyStatement
import Definitions.hex_39.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteCaseCuspFormFibreSlopeGeBound
import Theorems.hex_51.hex_05.Thm_GlobalTheory_DefFibre_subsingleton_idx
import Theorems.hex_f4.hex_10.Thm_GlobalTheory_DualWeyl_dim_pos
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.Pj GlobalTheory.DualWeyl GlobalTheory.AllWt
  GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.DefPt ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open scoped Matrix Classical
open GlobalTheory GlobalTheory.DefFibre
namespace GlobalTheory.DefFibre
theorem _root_.solution {N : ℕ} (la : Fin N → ℕ) (hla : Antitone la) (h : N = 0) : dim la = 1 := by
  haveI := subsingleton_idx N la h
  have h1 := dim_pos hla
  have h2 : dim la ≤ 1 := by rw [dim_eq_card]; exact Fintype.card_le_one_iff_subsingleton.2 inferInstance
  omega
end GlobalTheory.DefFibre
