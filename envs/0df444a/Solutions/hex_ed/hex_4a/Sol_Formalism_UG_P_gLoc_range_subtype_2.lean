-- Prove2me | solution 2 for Formalism.UG.P.gLoc_range_subtype
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:43:36.431631+00:00
-- url     : https://prove2.me/submissions/68ea7ef7-7358-4a64-bc4b-681b7d4254a7

import Definitions.hex_8c.hex_de.Def_Formalism_SatakeDualWeyl_StatementG
import Definitions.hex_ef.hex_96.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Transport
import Definitions.hex_8e.hex_04.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stabstd
import Definitions.hex_bc.hex_be.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelvsplit
import Definitions.hex_75.hex_b4.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_LocalAlgebraInertPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix TensorProduct NumberField IsDedekindDomain
open Formalism Formalism.UG Formalism.UG.P
open Formalism.UG
variable {A L : Type} [CommRing A] [CommRing L] {n : Type} [Fintype n] [DecidableEq n]
theorem solution {R : Type} [CommRing R] (S : Subring R) (x : R) :
    x ∈ Set.range S.subtype ↔ x ∈ S := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
