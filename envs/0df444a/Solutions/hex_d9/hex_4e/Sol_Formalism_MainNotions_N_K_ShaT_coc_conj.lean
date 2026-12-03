-- Prove2me | solution 1 for Formalism.MainNotions.N.K.ShaT.coc_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:46:05.224161+00:00
-- url     : https://prove2.me/submissions/b9bd1fbd-785b-4783-b767-204b667dcbad

import Definitions.hex_d3.hex_3f.Def_Formalism_AdmissibleDesigns_BlockTwistedCyclotomic
import Definitions.hex_68.hex_cb.Def_ReciprocityTheory_GaloisValuations_ArithOfA
import Definitions.hex_81.hex_6e.Def_Formalism_AdmissibleDesigns_CocZeroOfUnr
import Theorems.hex_d4.hex_24.Thm_Formalism_MainNotions_N_K_ShaT_coc_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Finset Classical Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.ShaT
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K
open Formalism.MainNotions.N.K.QS Formalism.RepresentationBoundsCohomology.FIN Pointwise
variable {R G M : Type} [CommRing R] [Group G] [AddCommGroup M] [Module R M] (ρ : Representation R G M)
namespace Formalism.MainNotions.N.K.ShaT
theorem _root_.solution (c : coZ1s ρ) (σ n : G) (hn : ∀ m, ρ n m = m) :
    (c : G → M) (σ * n * σ⁻¹) = ρ σ ((c : G → M) n) := by
  have h1 := c.2 (σ * n) σ⁻¹
  have h2 := c.2 σ n
  have h3 := c.2 σ σ⁻¹
  rw [mul_inv_cancel, coc_one] at h3
  rw [h1, h2, map_mul, Module.End.mul_apply, hn]
  have : (c : G → M) σ + ρ σ ((c : G → M) σ⁻¹) = 0 := h3.symm
  rw [← sub_eq_zero]
  have e : (c : G → M) σ + ρ σ ((c : G → M) n) + ρ σ ((c : G → M) σ⁻¹) - ρ σ ((c : G → M) n) =
      (c : G → M) σ + ρ σ ((c : G → M) σ⁻¹) := by abel
  rw [e, this]
end Formalism.MainNotions.N.K.ShaT
