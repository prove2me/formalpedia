-- Prove2me | solution 2 for UpperTheory.V.Loc.R0.tm_tmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:37:04.608982+00:00
-- url     : https://prove2.me/submissions/819d2ce6-dbc8-47da-83fa-5c7d237f0f5e

import Definitions.hex_e6.hex_c4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_MemGKBot
import Definitions.hex_a1.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_MemFilDDiag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal TensorProduct Module UpperTheory.V.Loc Topology
open UpperTheory UpperTheory.V UpperTheory.V.Loc UpperTheory.V.Loc.R0
variable {l : ℕ} [Fact l.Prime]
variable {G A V V' : Type} [Group G] [CommRing A] [Algebra ℚ_[l] A] [AddCommGroup V] [Module A V]
  [Module ℚ_[l] V] [IsScalarTower ℚ_[l] A V] [AddCommGroup V'] [Module A V'] [Module ℚ_[l] V']
  [IsScalarTower ℚ_[l] A V']
theorem solution {B : Type} [AddCommGroup B] [Module ℚ_[l] B] (f : V →ₗ[A] V') (v : V) (b : B) :
    tm l B f (v ⊗ₜ b) = f v ⊗ₜ b := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
