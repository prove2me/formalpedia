-- Prove2me | solution 1 for GroundTheory.Global.HeckeCharacter.pow_toIdele
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:37:36.954783+00:00
-- url     : https://prove2.me/submissions/83aea596-573a-4e80-8128-13e5353eb3d7

import Mathlib
import Definitions.hex_ca.hex_a0.Def_GroundTheory_GlobalFields_TateThesis_DedekindZetaContinuation
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
import Definitions.hex_b6.hex_60.Def_GroundTheory_GlobalFields_TateThesis_NonvanishingPrimes

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Complex Topology Filter
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
open GroundTheory.Global.HeckeCharacter
variable (χ : HeckeCharacter K)
namespace GroundTheory.Global.HeckeCharacter
theorem _root_.solution (n : ℕ) (x : IdeleGroup K) : (χ ^ n).toIdele x = χ.toIdele x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ n ih => rw [pow_succ, pow_succ, ← ih]; rfl
end GroundTheory.Global.HeckeCharacter
