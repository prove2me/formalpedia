-- Prove2me | solution 1 for GlobalTheory.Vert.exists_smulHom_pow_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:42:37.973725+00:00
-- url     : https://prove2.me/submissions/5ab8031d-f048-459e-9a23-2f7610d35a43

import Mathlib
import Definitions.hex_b9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsLinearMapMultilinearMapBaseChange
import Definitions.hex_88.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFrameOfBijectiveStalk
import Definitions.hex_e2.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToNatLengthEqRangeAddRange
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.QCoh GlobalTheory.Twist GlobalTheory.CechPic
open GlobalTheory GlobalTheory.Vert
variable {X Y : Scheme.{0}} (R : Type) [CommRing R] [Algebra R Γ(X, ⊤)]
variable {F G : X.Modules} {M N : LB X} {S : ShortComplex X.Modules}
variable {R}
namespace GlobalTheory.Vert
theorem _root_.solution [CompactSpace X] [IsFiniteQC F] (a : Γ(X, ⊤))
    (h : ∀ x ∈ support F, x ∉ X.basicOpen a) : ∃ m : ℕ, smulHom F (a ^ m) = 0 := by
  let i := (annihilatorSheaf F).subschemeι
  have : CompactSpace (annihilatorSheaf F).subscheme :=
    QuasiCompact.compactSpace_of_compactSpace i
  have hb : (annihilatorSheaf F).subscheme.basicOpen (i.appTop a) = ⊥ := by
    refine (Scheme.preimage_basicOpen i a).symm.trans (eq_bot_iff.2 fun y hy => ?_)
    exact h _ (range_annihilatorSheaf_subschemeι F ▸ ⟨y, rfl⟩) hy
  obtain ⟨m, hm⟩ := (Scheme.isNilpotent_iff_basicOpen_eq_bot _).2 hb
  refine ⟨m, ?_⟩
  have e := pushforward_map_smulHom i (onAnnihilator F) (a ^ m)
  rw [map_pow, hm, smulHom_zero, Functor.map_zero] at e
  rw [← cancel_mono (isoPushforwardOnAnnihilator F).hom, smulHom_comp, zero_comp]
  exact (congrArg _ e.symm).trans comp_zero
end GlobalTheory.Vert
