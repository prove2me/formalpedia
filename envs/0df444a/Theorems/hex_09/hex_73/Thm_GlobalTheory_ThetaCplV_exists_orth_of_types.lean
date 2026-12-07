-- Prove2me | Theorems.hex_09.hex_73.Thm_GlobalTheory_ThetaCplV_exists_orth_of_types
-- name    : GlobalTheory.ThetaCplV.exists_orth_of_types
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:13:53.22249+00:00
-- url     : https://prove2.me/theorems/0973151e-2844-5a8f-931d-2e5aefecb79b
-- title:
--   Theta Cpl V: exists orth of types
-- statement:
--   The Theta Cpl V construction uses the exists orth of types property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFundamentalDomainMulRight.lean#L34-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFundamentalDomainMulRight.lean#L34-L134

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_00.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOfMemSpanImage
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_9c.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMulRightInvariantHaarAdelicUnitaryGroupHermiti
import Definitions.hex_ee.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHermitianTwistToHermitian
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopology
import Definitions.hex_5d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFundamentalDomainMulRight
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_ef.hex_ac.Thm_GlobalTheory_Grow_IsQuotIntL1_conj
import Theorems.hex_3a.hex_81.Thm_GlobalTheory_Grow_RapidDec_conj
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThetaCplV
open scoped ComplexConjugate
open GlobalTheory.ThetaFacCompl
variable {M : Type*} [AddCommGroup M] [Module ℂ M] {Gr : Type*} [Group Gr]

theorem GlobalTheory.ThetaCplV.exists_orth_of_types (Z : Submodule ℂ M) (q : M → M → ℂ)
    (hadd : ∀ a ∈ Z, ∀ b ∈ Z, ∀ c ∈ Z, q (a + b) c = q a c + q b c)
    (hsmul : ∀ a ∈ Z, ∀ c ∈ Z, ∀ t : ℂ, q (t • a) c = t * q a c)
    (hherm : ∀ a ∈ Z, ∀ b ∈ Z, q b a = conj (q a b)) (hpos : ∀ a ∈ Z, q a a = 0 → a = 0)
    (ρ : Gr →* Module.End ℂ M) (hZ : ∀ k, ∀ a ∈ Z, ρ k a ∈ Z)
    (hinv : ∀ k, ∀ a ∈ Z, ∀ b ∈ Z, q (ρ k a) (ρ k b) = q a b)
    (N : Submodule ℂ M) (hNZ : N ≤ Z) (hN : ∀ k, ∀ a ∈ N, ρ k a ∈ N)
    (hfin : ∀ a ∈ N, FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k => ρ k a)))
    (f : M) (hf : f ∈ Z)
    (hadm : FiniteDimensional ℂ
      (Submodule.span ℂ (typeSet ρ Z (Submodule.span ℂ (Set.range fun k => ρ k f))))) :
    ∃ n ∈ N, ∀ m ∈ N, q m (f - n) = 0 := by sorry
