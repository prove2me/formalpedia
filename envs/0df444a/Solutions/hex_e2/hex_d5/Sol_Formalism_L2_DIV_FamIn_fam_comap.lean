-- Prove2me | solution 1 for Formalism.L2.DIV.FamIn.fam_comap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:18:10.11258+00:00
-- url     : https://prove2.me/submissions/8e1adf48-f2e4-4c71-9ff8-2e039a9aedd5

import Mathlib
import Definitions.hex_a1.hex_ff.Def_Formalism_LocalToGlobal_Divisibility_HeckeCSDICommTrRep
import Definitions.hex_22.hex_d6.Def_Formalism_LocalToGlobal_Divisibility_ColumnFamilyPlaceCharacterComap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.DivisionValues Formalism.L2.Indef
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
open Formalism.L2.DIV.FamIn
variable {T T' : Type} {m : ℕ} (A : FamIn K G Pl0 T m)
namespace Formalism.L2.DIV.FamIn
theorem _root_.solution (f : T' → T) (μ0' : T') : (A.comap f μ0').fam = A.fam.comap f μ0' := rfl
end Formalism.L2.DIV.FamIn
