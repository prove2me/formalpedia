-- Prove2me | solution 1 for Formalism.L2.Col.DecoSet.finite_orbits
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T07:40:36.016376+00:00
-- url     : https://prove2.me/submissions/1e938005-08f8-435f-840f-6defc41498ee

import Mathlib
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Theorems.hex_8a.hex_2a.Thm_Formalism_L2_Col_DecoSet_finite_reps
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
namespace Formalism.L2.Col
namespace DecoSet
theorem _root_.solution (hE : PosStar E) (Γ : Subgroup (UF E n × GLG E n SG))
    (hΓ : ∀ g : UF E n, (g, (1 : GLG E n SG)) ∈ Γ) :
    Finite (MulAction.orbitRel.Quotient Γ (DecoSet E n ST SG)) := by
  obtain ⟨s, hs, hrep⟩ := DecoSet.finite_reps (E := E) (n := n) (ST := ST) (SG := SG) hE
  haveI : Finite s := hs.to_subtype
  refine Finite.of_surjective
    (fun x : s => (Quotient.mk _ x.1 : MulAction.orbitRel.Quotient Γ (DecoSet E n ST SG))) ?_
  intro z
  induction z using Quotient.inductionOn with
  | h d =>
    obtain ⟨d0, hd0, g, rfl⟩ := hrep d
    refine ⟨⟨d0, hd0⟩, ?_⟩
    have hmem : (g, (1 : GLG E n SG)) • d0 ∈ MulAction.orbit Γ d0 := ⟨⟨(g, 1), hΓ g⟩, rfl⟩
    exact (Quotient.sound (s := MulAction.orbitRel Γ (DecoSet E n ST SG)) hmem).symm
end DecoSet
end Formalism.L2.Col
