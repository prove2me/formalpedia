-- Prove2me | solution 1 for GroundTheory.ProfCoh.principalPresentation_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:54:04.645656+00:00
-- url     : https://prove2.me/submissions/524efb38-c4c2-4229-bc0f-c51b49e4abe0

import Mathlib
import Definitions.hex_19.hex_c7.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_ClassFieldGSUnram
import Definitions.hex_29.hex_cc.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_ClassFieldGSPresentation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open NumberField IsDedekindDomain GroundTheory.Global GroundTheory.Global.IdeleGroup Function
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
variable (S)
namespace GroundTheory.ProfCoh
theorem _root_.solution (x : Kˣ) :
    principalPresentation S x =
      (fun w : S ↦ finiteProj w.1 (diagonal K x), Multiplicative.ofAdd (divS S (Additive.ofMul x))) :=
  rfl
end GroundTheory.ProfCoh
