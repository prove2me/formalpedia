-- Prove2me | Theorems.hex_3e.hex_72.Thm_Formalism_L2_G_RelativeIndexFlags_Core_descentLattice_eq_span_weyl
-- name    : Formalism.L2.G.RelativeIndexFlags.Core.descentLattice_eq_span_weyl
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:15:30.501151+00:00
-- url     : https://prove2.me/theorems/3e72e1f7-0e17-5dc5-a387-d25f50141808
-- title:
--   Core: descent Lattice eq span weyl
-- statement:
--   The Core construction uses the descent Lattice eq span weyl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/IntegralWeylLatticeSpan/RowActWeylMemDescentLattice.lean#L66-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/IntegralWeylLatticeSpan/RowActWeylMemDescentLattice.lean#L66-L86

import Definitions.hex_1b.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_WeylLatticeDescent
import Definitions.hex_c2.hex_72.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_WeylEqSpanInt
import Definitions.hex_d1.hex_ba.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_EvenBlockRowActionEval
import Definitions.hex_51.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_RowActWeylMemDescentLattice
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.BasicNotions Formalism.L2.Forms
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.RelativeIndexFlags Formalism.L2.G.RelativeIndexFlags.Core
open Formalism.L2.G.Cmp Formalism.L2.G.RelativeIndexFlags

theorem Formalism.L2.G.RelativeIndexFlags.Core.descentLattice_eq_span_weyl {O Kf : Type} [CommRing O] [Field Kf] [Algebra O Kf]
    (hinj : Function.Injective (algebraMap O Kf)) (m : ℕ) (lam : Fin (m + 1) → ℤ) (hlam : Antitone lam)
    (g : Matrix (Fin (m + 1)) (Fin (m + 1)) Kf) (hg : IsUnit g.det) :
    Dl0 O m lam (colSpan O g) = Submodule.span O
      ((fun f0 : MvPolynomial (Fin (m + 1) × Fin (m + 1)) ℤ =>
          (g.det ^ (-(lam (Fin.last m)))) • rowAct Kf g⁻¹ (map (Int.castRingHom Kf) f0)) ''
        (weyl ℤ (m + 1) (m + 1) le_rfl (nuOf lam) : Set (MvPolynomial (Fin (m + 1) × Fin (m + 1)) ℤ))) := by sorry
