-- Prove2me | solution 1 for Formalism.L2.Pj.torusAt_r
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:07:30.529583+00:00
-- url     : https://prove2.me/submissions/01000d65-8f03-40d3-94a8-a139affcb6d8

import Definitions.hex_b7.hex_9d.Def_Formalism_LocalToGlobal_ProjectiveLattices_EtArch
import Definitions.hex_d2.hex_46.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyHolds
import Definitions.hex_bf.hex_99.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TorusAtData
import Definitions.hex_bd.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TorusAtDataPf
import Definitions.hex_67.hex_fc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TorusAtPf
import Definitions.hex_8b.hex_f5.Def_Formalism_LocalToGlobal_ProjectiveLattices_EtArchPf
import Theorems.hex_b7.hex_26.Thm_ReciprocityTheory_ChartRestriction_G_FD_QuadraticCoefficientForms_card_Psi_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open ReciprocityTheory.ChartRestriction.G.I2
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace Formalism.L2.Pj
theorem _root_.solution {r : ℕ} {X : ReciprocityTheory.ChartRestriction.G.FD.Data E r} {x : ReciprocityTheory.ChartRestriction.G.FD.Frame X.Ψ r} (A : TorusAt X x) :
    A.T.r = r := by
  obtain ⟨τ⟩ : Nonempty X.Ψ :=
    Fintype.card_pos_iff.1 (ReciprocityTheory.ChartRestriction.G.FD.QuadraticCoefficientForms.card_Psi_pos (X := X))
  have h := A.T.dim_conj τ.1
  rw [A.dim_pos τ, A.dim_neg τ] at h
  have := X.p0_le
  omega
end Formalism.L2.Pj
