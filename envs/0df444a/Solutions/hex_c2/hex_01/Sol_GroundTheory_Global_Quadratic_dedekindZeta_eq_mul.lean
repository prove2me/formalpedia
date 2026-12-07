-- Prove2me | solution 1 for GroundTheory.Global.Quadratic.dedekindZeta_eq_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:31:38.725244+00:00
-- url     : https://prove2.me/submissions/40a63b63-bda8-4ae3-b223-a40f600979b8

import Mathlib
import Definitions.hex_3f.hex_a4.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHeckeCorrespondence
import Definitions.hex_d9.hex_7b.Def_GroundTheory_GlobalFields_Artin_OneDimL
import Definitions.hex_e5.hex_85.Def_GroundTheory_GlobalFields_Artin_OneDimExistence
import Definitions.hex_a2.hex_2b.Def_GroundTheory_GlobalFields_Artin_AbelianHecke
import Definitions.hex_96.hex_23.Def_GroundTheory_GlobalFields_Artin_Regular
import Definitions.hex_56.hex_9c.Def_GroundTheory_GlobalFields_AnalyticClassNumber_ClassNumberFormula
import Definitions.hex_c1.hex_b6.Def_GroundTheory_LocalFields_ArtinConductor
import Definitions.hex_0d.hex_43.Def_GroundTheory_GlobalFields_AnalyticClassNumber_Quadratic
import Theorems.hex_86.hex_1e.Thm_GroundTheory_Global_Quadratic_isPrimitive_kronecker
import Theorems.hex_e6.hex_2a.Thm_GroundTheory_Global_Quadratic_heckeCharacter_kronecker
import Theorems.hex_3e.hex_67.Thm_GroundTheory_Global_Quadratic_dedekindZeta_rat
import Theorems.hex_c3.hex_2e.Thm_GroundTheory_Global_Quadratic_character_leftRegular
import Theorems.hex_75.hex_68.Thm_GroundTheory_Global_Artin_artinL_leftRegular
import Theorems.hex_f1.hex_62.Thm_GroundTheory_Global_DirichletHecke_LFunction_heckeCharacter
import Theorems.hex_3c.hex_b1.Thm_GroundTheory_Global_artinL_add
import Theorems.hex_5a.hex_c2.Thm_GroundTheory_Global_artinL_eq_LFunction
import Theorems.hex_c3.hex_f5.Thm_GroundTheory_Global_artinL_one
import Theorems.hex_8d.hex_df.Thm_GroundTheory_LocalField_character_leftRegular


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open NumberField IsDedekindDomain Filter Topology Complex NumberField.InfinitePlace NumberField.Units
open scoped Real
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Quadratic
variable (K : Type) [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
namespace GroundTheory.Global.Quadratic
theorem _root_.solution {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s = riemannZeta s * DirichletCharacter.LFunction (kronecker K) s := by
  have := Fintype.ofFinite Gal(K/ℚ)
  rw [← Artin.artinL_leftRegular (K := ℚ) hs, character_leftRegular, artinL_add _ _ hs,
    artinL_one hs, artinL_eq_LFunction _ hs, dedekindZeta_rat hs,
    show heckeCharacterOfChar (galChar K) = DirichletHecke.heckeCharacter (kronecker K) from
      (heckeCharacter_kronecker K).symm,
    DirichletHecke.LFunction_heckeCharacter _ (isPrimitive_kronecker K) hs]
end GroundTheory.Global.Quadratic
