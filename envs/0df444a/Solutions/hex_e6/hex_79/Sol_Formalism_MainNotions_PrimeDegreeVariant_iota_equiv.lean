-- Prove2me | solution 1 for Formalism.MainNotions.PrimeDegreeVariant.iota_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:41:27.338138+00:00
-- url     : https://prove2.me/submissions/032da225-b55d-45bd-b7be-79363bb06b5c

import Mathlib
import Definitions.hex_63.hex_e7.Def_Formalism_LocalRingCardinality_PrincipalHermitianLattice
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_6f.hex_90.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_NonsquarefreeMonicBoundHolds
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.PrimeDegreeVariant
open Formalism.BasicNotions MvPolynomial
open NumberField IsDedekindDomain
attribute [local instance] finiteLevelGroupFintype
attribute [instance] GSp.nacg GSp.ips GSp.fd
attribute [instance] Prov.nacgEE Prov.ipsEE Prov.fdEE
variable {D : D7} {X : BaseLevelRowSide D}
namespace Formalism.MainNotions.PrimeDegreeVariant
theorem _root_.solution (Y : Prov D X) (hB : MultiplicityEquivariance Y) (μ : D.what₂.Tup) (g : G0g D.nd) (x : Y.sK.Amb μ) :
    Y.sK.iota μ (Y.actAmb μ g x) = Y.actEE g (Y.sK.iota μ x) := by
  obtain ⟨act, hio, h0, hm⟩ := hB
  have hd : ∀ j, j ≤ D.R.m → ∀ (g : G0g D.nd) (y : Y.sK.Mult μ j),
      Y.sK.downTo μ j (act μ j g y) = act μ 0 g (Y.sK.downTo μ j y) := by
    intro j
    induction j with
    | zero =>
      intro _ g y
      rfl
    | succ j ih =>
      intro hj g y
      show Y.sK.downTo μ j (Y.sK.io μ j (act μ (j + 1) g y)) =
        act μ 0 g (Y.sK.downTo μ j (Y.sK.io μ j y))
      rw [hio μ j (by omega) g y, ih (by omega) g]
  have ht : (Y.sK.multTop μ).symm (Y.actAmb μ g x) = act μ D.R.m g ((Y.sK.multTop μ).symm x) := by
    apply (Y.sK.multTop μ).injective
    rw [LinearIsometryEquiv.apply_symm_apply, hm μ g, LinearIsometryEquiv.apply_symm_apply]
  show Y.sK.multZero μ (Y.sK.downTo μ D.R.m ((Y.sK.multTop μ).symm (Y.actAmb μ g x))) =
    Y.actEE g (Y.sK.multZero μ (Y.sK.downTo μ D.R.m ((Y.sK.multTop μ).symm x)))
  rw [ht, hd D.R.m le_rfl g, h0 μ g]
end Formalism.MainNotions.PrimeDegreeVariant
