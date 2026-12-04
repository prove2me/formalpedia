-- Prove2me | solution 1 for GlobalTheory.OneMapBase.oneMapRow0_of_rows_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T14:30:18.449365+00:00
-- url     : https://prove2.me/submissions/392d1edd-a9ed-45ef-b29a-4b8a262e0f1e

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_bd.hex_53.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SecBCAndCuspBC
import Definitions.hex_37.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ActLevAndActBC
import Definitions.hex_4d.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMapRow0OfRowsSmul
import Theorems.hex_29.hex_9f.Thm_GlobalTheory_OneMapBase_equivAt_smul
import Theorems.hex_c1.hex_5f.Thm_GlobalTheory_OneMapBase_phRat_smul
import Theorems.hex_6c.hex_42.Thm_GlobalTheory_OneMapBase_oneMapRow0_of_rows
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open scoped TensorProduct
open GlobalTheory GlobalTheory.OneMapBase
open Formalism Formalism.IndefR Formalism.IndefR.FWT Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links
  Formalism.IndefR.Mult Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
variable (T : CoreJ D) [Algebra T.Q.c.F D.what₂.LL] (R : RealDat D A T.Q.c.F)
  (κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1))
  (v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec)
  (O : ∀ i, OMDat T.toCore R i Unit (fun _ => A.μ0)) (i : Fin D.R.m)
namespace GlobalTheory.OneMapBase
theorem _root_.solution (cc : (T.U ((i : ℕ) + 1) (O i).s0).Comp → ℂ) (ph u u' : ℂ) (hu : u ≠ 0) (hu' : u' ≠ 0)
    (hpins : OMPins T R κ v₀ O i)
    (hequiv : (O i).EquivAt (κ i) (u • cc))
    (hid : OneMapRow (T.Q.Xo ((i : ℕ) + 1)) (O i).c' (Wc D i)
      (unfBC (O i).hle (T.U ((i : ℕ) + 1)) (inC (O i).c')) (O i).dict (O i).mu (xiR D) (wtA (κ i))
      (actLev (O i).c' (O i).lev2) (O i).dδ (O i).Cl' (O i).w (O i).La (O i).Nc (O i).gam (O i).vol (O i).ep (O i).io
      (O i).thAd (O i).Plc D.what₂.embLL.toRatAlgHom.fieldRange
      (cusp (T.Q.Xo ((i : ℕ) + 1)) (O i).c' (unfBC (O i).hle (T.U ((i : ℕ) + 1))) (wtA (κ i)) (Vc D i).rank) cc ph)
    (hrat : (O i).PhRat (κ i) (v₀ i (sg0 D A)) (u' • cc) (u' * ph)) :
    OneMapRow0 T R κ v₀ O i := by
  have h1 := equivAt_smul (O i) (κ i) u⁻¹ hequiv
  have h2 := phRat_smul (O i) (κ i) u'⁻¹ hrat
  rw [inv_smul_smul₀ hu] at h1
  rw [inv_smul_smul₀ hu', inv_mul_cancel_left₀ hu'] at h2
  exact oneMapRow0_of_rows T R κ v₀ O i cc ph hpins h1 hid h2
end GlobalTheory.OneMapBase
