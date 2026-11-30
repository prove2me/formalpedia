-- Prove2me | solution 1 for GlobalTheory.TwistChar.exists_unit_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:19:02.379167+00:00
-- url     : https://prove2.me/submissions/c68648b8-1f63-4dd1-80e5-d2153d275e99

import Mathlib
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_XiValIffXiAt
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Definitions.hex_bd.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Jets_EmbShortThLeThetaPlain
import Definitions.hex_a3.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsRootNear
import Definitions.hex_bf.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousCharacterFiniteOrderIntegralUnits
import Definitions.hex_fd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemRangeOfOneTmulMem
import Definitions.hex_40.hex_01.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsTwistCharacterUnitsModSpecialIdeal
import Theorems.hex_27.hex_5f.Thm_GlobalTheory_AdLat_RootNear_exists_idem
import Theorems.hex_4f.hex_f4.Thm_GlobalTheory_AdLat_RootNear_inclHat_integral
import Theorems.hex_ca.hex_5f.Thm_GlobalTheory_AdLat_RootNear_unit_of_integral


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj GlobalTheory.FinalJoin GlobalTheory.CompRat
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TwistChar
open GlobalTheory.AdLat GlobalTheory.AdLat.RootNear
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.TwistChar
theorem _root_.solution (N : ℕ) (b b' k : intHat F E) (h : b * b' = 1 + (N : intHat F E) * k) :
    ∃ y : (intHat F E)ˣ, ∃ w, (y : intHat F E) = b + (N : intHat F E) * w := by
  obtain ⟨e, f, hee, hef, hun⟩ :=
    exists_idem (fun v : HeightOneSpectrum (𝓞 F) => v.adicCompletionIntegers F) N
  have hu := unit_of_integral (inclHat F E) (inclHat_integral F E) (e * N) hun k
  have h1 := congrArg (inclHat F E) hee
  have h2 := congrArg (inclHat F E) hef
  rw [map_mul, map_natCast] at hu
  rw [map_mul] at h1
  rw [map_sub, map_one, map_mul, map_natCast] at h2
  generalize inclHat F E e = e' at *
  generalize inclHat F E f = f' at *
  have h3 : (e' * b + (1 - e')) * (e' * b' + (1 - e')) = 1 + e' * N * k := by
    linear_combination e' * h + (b * b' - b - b' + 1) * h1
  rw [← h3] at hu
  obtain ⟨y, hy⟩ := isUnit_of_mul_isUnit_left hu
  exact ⟨y, f' * (1 - b), by rw [hy]; linear_combination (1 - b) * h2⟩
end GlobalTheory.TwistChar
