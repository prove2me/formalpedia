-- Prove2me | solution 1 for Formalism.L2.DIV.bc_polOfVV_comap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T10:54:41.334333+00:00
-- url     : https://prove2.me/submissions/00c823ef-fcc1-4681-a6f9-566e02af8ef9

import Definitions.hex_d0.hex_a0.Def_Formalism_LocalToGlobal_Columns_CoefModX
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Definitions.hex_c2.hex_9d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_TauLatticeLatticeHolds
import Definitions.hex_71.hex_9f.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_BaseCh

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] {n : ℕ}
namespace Formalism.L2.DIV
theorem _root_.solution (lam : ι → DomWeight n) (N : Submodule (𝓞 K) (Pol K ι n)) (hN : ∀ F ∈ N, F ∈ VV K lam) :
    polOfVV lam (N.comap ((VV K lam).subtype.restrictScalars (𝓞 K))) = N := by
  ext F
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hF
    exact ⟨⟨F, hN F hF⟩, hF, rfl⟩
end Formalism.L2.DIV
