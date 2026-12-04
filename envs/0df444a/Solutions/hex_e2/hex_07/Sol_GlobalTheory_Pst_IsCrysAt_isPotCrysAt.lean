-- Prove2me | solution 1 for GlobalTheory.Pst.IsCrysAt.isPotCrysAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:37:21.25293+00:00
-- url     : https://prove2.me/submissions/cb390231-2968-420f-b2cd-6847aa3278d1

import Mathlib
import Definitions.hex_df.hex_26.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalLetter
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial TensorProduct Module
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne
open GlobalTheory GlobalTheory.Pst
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l) (ι : Om l ≃+* ℂ)
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
  {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
variable {Gw : Subgroup (Ω ≃ₐ[E] Ω)} (Bw : LocBridge l E Ω Gw O) {a : ℕ}
  (r : ↥Gw →* GL (Fin a) (Om l))
omit [NumberField E]
namespace GlobalTheory.Pst
namespace IsCrysAt
theorem _root_.solution (hr : IsCrysAt P Bw r) : IsPotCrysAt P Bw r := by
  obtain ⟨LL', r', h1, h2⟩ := hr
  exact ⟨LL', r', h1, Bw.Kw, le_rfl, h2⟩
end IsCrysAt
end GlobalTheory.Pst
