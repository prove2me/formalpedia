-- Prove2me | solution 1 for P2M_GlobalTheory_FitHecke_isConjPl_symm__1759e1cf9db7
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:20:41.930284+00:00
-- url     : https://prove2.me/submissions/f0e1cda4-8df3-4b71-95c8-3e7a41467d3b

import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_f5.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SideMultiplicityFamily
import Theorems.hex_92.hex_ed.Thm_P2M_GlobalTheory_FitHecke_conj_conj__6a9747ccf75a
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
noncomputable section
open GlobalTheory GlobalTheory.FitHecke
variable {R : Ranks}
theorem solution {H : Host R} {P P' : PlE H} (h : IsConjPl H P P') : IsConjPl H P' P := by
  exact fun x y e =>
  (h y x (by rw [e, conj_conj'])).symm
