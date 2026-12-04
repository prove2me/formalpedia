-- Prove2me | solution 1 for GlobalTheory.GO.PlTie.WtEq.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:13:01.911662+00:00
-- url     : https://prove2.me/submissions/273d39d0-2136-4dc0-b029-c1f182ee189a

import Mathlib
import Definitions.hex_b5.hex_8f.Def_Formalism_SharpRestriction_GrowthBounds_DataGChain
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Definitions.hex_f4.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GlobSpecOfExists

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GO
open NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.L2.DIV
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
namespace GlobalTheory.GO
namespace PlTie.WtEq
theorem _root_.solution {X : Fields} {P : Places p O Kf} {T : PlTie X P} (hp : p.Prime) {n : ℕ} {hn : n = P.m + 1}
    {lam : X.Tau → DomWeight n} {c c' : ℤ} (h : T.WtEq hn lam c) (h' : T.WtEq hn lam c') : c = c' := by
  have v : Fin P.nV := ⟨0, T.nV_pos_of_prime hp⟩
  have s : Fin (P.n' v) := ⟨0, lt_of_lt_of_le two_pos (P.setting v).two_le⟩
  exact add_left_cancel ((h v s 0).symm.trans (h' v s 0))
end PlTie.WtEq
end GlobalTheory.GO
