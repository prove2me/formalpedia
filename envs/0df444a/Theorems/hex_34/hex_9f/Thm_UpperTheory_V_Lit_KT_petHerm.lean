-- Prove2me | Theorems.hex_34.hex_9f.Thm_UpperTheory_V_Lit_KT_petHerm
-- name    : UpperTheory.V.Lit.KT.petHerm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T10:24:22.36048+00:00
-- url     : https://prove2.me/theorems/349f7934-81af-52fd-8cdc-27933bd5e088
-- title:
--   KT: pet Herm
-- statement:
--   The KT construction uses the pet Herm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/CocycleCoefficients/PetHerm.lean#L31-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/CocycleCoefficients/PetHerm.lean#L31-L91

import Definitions.hex_6b.hex_98.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_CoefFieldEq
import Definitions.hex_1e.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_Thorne
import Definitions.hex_25.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_Hypotheses2
import Definitions.hex_7d.hex_9c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AutomorphicRankinSelberg_VolMap
import Definitions.hex_36.hex_05.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AutomorphicRankinSelberg_StripIm
import Definitions.hex_0e.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AutomorphicRankinSelberg_TailFin
import Definitions.hex_1d.hex_65.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AutomorphicRankinSelberg_VolumeOpenPosUpperHalfPlane
import Definitions.hex_77.hex_5b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_CocycleCoefficients_PetHerm
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_15.hex_b5.Thm_Formalism_HermitianLattices_Ext_L3_HU_InP_conj
import Theorems.hex_68.hex_45.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InI_conj
import Theorems.hex_a9.hex_74.Thm_Formalism_L2_Col_IsOver_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_87.hex_89.Thm_GlobalTheory_IdemModTwo_SplitAt_conj
import Theorems.hex_d8.hex_24.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_conj
import Theorems.hex_e2.hex_86.Thm_GlobalTheory_ThetaConj_IsLat_conj
import Theorems.hex_69.hex_85.Thm_GlobalTheory_TrueGeo_ExtConj_conj
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_18.hex_76.Thm_P2M_GlobalTheory_UnitaryHeckeBaseChange_Comparison__conj_19ccfbdd0c08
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N GlobalTheory.GalOfCusp GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published.Kato UpperTheory.V.Lit CongruenceSubgroup
open scoped Matrix MatrixGroups ModularForm ComplexConjugate
open UpperHalfPlane MeasureTheory

theorem UpperTheory.V.Lit.KT.petHerm :
    ∀ (M k : ℕ), 0 < M → (∀ f g h : CuspForm (Gamma1 M) (k : ℤ), pet M k f (g + h : CuspForm (Gamma1 M) (k : ℤ)) = pet M k f g + pet M k f h) ∧ (∀ (c : ℂ) (f g : CuspForm (Gamma1 M) (k : ℤ)), pet M k f (c • g : CuspForm (Gamma1 M) (k : ℤ)) = c * pet M k f g) ∧
    (∀ f g : CuspForm (Gamma1 M) (k : ℤ), pet M k g f = conj (pet M k f g)) ∧ ∀ f : CuspForm (Gamma1 M) (k : ℤ), pet M k f f = 0 → f = 0 := by sorry
