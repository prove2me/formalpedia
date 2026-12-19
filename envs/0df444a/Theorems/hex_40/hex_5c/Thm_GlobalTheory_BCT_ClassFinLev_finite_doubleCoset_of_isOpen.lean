-- Prove2me | Theorems.hex_40.hex_5c.Thm_GlobalTheory_BCT_ClassFinLev_finite_doubleCoset_of_isOpen
-- name    : GlobalTheory.BCT.ClassFinLev.finite_doubleCoset_of_isOpen
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T13:12:06.963756+00:00
-- url     : https://prove2.me/theorems/405c85f5-88a2-5f59-a8f1-89a66d6033ce
-- title:
--   Class Fin Lev: finite double Coset of is Open
-- statement:
--   The Class Fin Lev construction uses the finite double Coset of is Open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDoubleCosetRationalProductOfLocalLevels.lean#L53-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDoubleCosetRationalProductOfLocalLevels.lean#L53-L68

import Definitions.hex_20.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernSum
import Definitions.hex_9c.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteUnitaryClassSetFinite
import Definitions.hex_bc.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenProductOfLocalLevelsUnitaryStatement
import Definitions.hex_e2.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDoubleCosetRationalProductOfLocalLevels
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.ClassFinLev
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem GlobalTheory.BCT.ClassFinLev.finite_doubleCoset_of_isOpen (K : Subgroup (finU E n)) (hK : IsOpen (K : Set (finU E n))) :
    Finite (DoubleCoset.Quotient (ratFinU E n : Set (finU E n)) (K : Set (finU E n))) := by sorry
