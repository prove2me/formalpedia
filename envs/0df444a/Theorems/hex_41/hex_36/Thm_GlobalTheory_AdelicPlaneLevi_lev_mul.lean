-- Prove2me | Theorems.hex_41.hex_36.Thm_GlobalTheory_AdelicPlaneLevi_lev_mul
-- name    : GlobalTheory.AdelicPlaneLevi.lev_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T22:57:36.355489+00:00
-- url     : https://prove2.me/theorems/41366de6-1c66-5127-9b1b-f6763f6444d1
-- title:
--   Adelic Plane Levi: lev mul
-- statement:
--   The Adelic Plane Levi construction uses the lev mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLeviElementTorusPart.lean#L92-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLeviElementTorusPart.lean#L92-L97

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_26.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviElementTorusPart
import Theorems.hex_0e.hex_96.Thm_GlobalTheory_LeviIso_IsFrame_lev_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.AdelicPlaneLevi
open Matrix
variable {R : Type} [CommRing R] {n : ℕ} (c : R →+* R) (J : Matrix (Fin n) (Fin n) R)
variable {c J}
variable {x y : Fin n → R} (hxx : fR c J x x = 0) (hyy : fR c J y y = 0) (hxy : fR c J x y = 1)
  (hyx : fR c J y x = -1)
include hxx hyy hxy hyx

theorem GlobalTheory.AdelicPlaneLevi.lev_mul (t s t' s' : R) (h1 : t * t' = 1) (h2 : s * s' = 1) :
    lev c J x y t s * lev c J x y t' s' = 1 := by sorry
