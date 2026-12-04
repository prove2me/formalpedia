-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LG.cls_princ_stab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T09:47:22.467164+00:00
-- url     : https://prove2.me/submissions/bfa22001-56b5-4a05-9716-c243fe31716a

import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_b5.hex_a9.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_ClassSet
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_17.hex_37.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stdform
import Definitions.hex_04.hex_38.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelaf
import Definitions.hex_f0.hex_3e.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapCls
import Theorems.hex_31.hex_eb.Thm_Formalism_MainNotions_Gaps_LG_cls_princ_move
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LG
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.UG.P
open scoped TensorProduct
variable {n : Type} [Fintype n] [DecidableEq n]
variable {L : Type} [CommRing L]
namespace Formalism.MainNotions.Gaps.LG
theorem _root_.solution (O : Subring L) (I : Ideal O) (t c' : O) (hI : I ≤ Ideal.span {t * c'}) (M : Submodule O (n → L))
    (h1 : ∀ x ∈ M, ∀ i, (t : L) * x i ∈ O) (h2 : ∀ y : n → L, (∀ i, y i ∈ O) → c' • y ∈ M)
    (g : GL n L) (hg : g ∈ princ (n := n) O.subtype I) : g ∈ stabGL M := by
  have key : ∀ g : GL n L, g ∈ princ (n := n) O.subtype I → ∀ x ∈ M, (g : Matrix n n L) *ᵥ x ∈ M := by
    intro g hg x hx
    obtain ⟨y, hy, hxy⟩ := cls_princ_move O I t c' hI M h1 g hg x hx
    rw [hxy]
    exact add_mem hx (h2 y hy)
  intro x
  refine ⟨key g hg x, fun hx => ?_⟩
  have := key g⁻¹ (inv_mem hg) _ hx
  rwa [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec] at this
end Formalism.MainNotions.Gaps.LG
