-- Prove2me | solution 3 for GroundTheory.ProfCoh.placesIdele_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:27:15.324592+00:00
-- url     : https://prove2.me/submissions/440506a7-f550-451c-867f-6a42f07282ff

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
theorem solution [Finite S] (a : ∀ w : S, (w.1.adicCompletion K)ˣ) :
    letI := Fintype.ofFinite S
    placesIdele S a = ∏ w : S, finiteEmbedding w.1 (a w) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold finiteEmbedding; first | rfl | simp_all | ring | omega | grind | aesop)
