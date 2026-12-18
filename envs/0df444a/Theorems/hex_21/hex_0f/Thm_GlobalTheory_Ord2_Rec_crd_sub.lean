-- Prove2me | Theorems.hex_21.hex_0f.Thm_GlobalTheory_Ord2_Rec_crd_sub
-- name    : GlobalTheory.Ord2.Rec.crd_sub
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T10:34:40.474767+00:00
-- url     : https://prove2.me/theorems/210f4390-672e-5257-a90e-b9ef2d6772d4
-- title:
--   Rec: crd sub
-- statement:
--   The Rec construction uses the crd sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsQuotientMapToGSProd.lean#L37-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsQuotientMapToGSProd.lean#L37-L42

import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_c9.hex_59.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_NormLeOneOfIntegralInt
import Definitions.hex_9f.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsQuotientMapToGSProd
import Theorems.hex_0f.hex_f7.Thm_Formalism_L2_SG_Pf_fibreCountingData_crd_sub
import Theorems.hex_d8.hex_e6.Thm_Formalism_L2_SG_PoincareInHH_Cut_GU_crd_sub
import Theorems.hex_2f.hex_95.Thm_PIW_MassDataColumns_crd_sub
import Theorems.hex_93.hex_98.Thm_PI_UnitaryGroupMassFormula_UJClassMass_crd_sub
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.Rec
variable {l : ℕ} [Fact l.Prime] (c : Coef l)
variable {c}

theorem GlobalTheory.Ord2.Rec.crd_sub {n : ℕ} (i : Ix c) {x y : Qbar l} (hx : x ∈ c.O) (hy : y ∈ c.O) :
    crd c n i (x - y) = crd c n i x - crd c n i y := by sorry
