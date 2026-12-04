-- Prove2me | solution 1 for Formalism.L2.Col.hlat_mu_of_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T18:17:53.776648+00:00
-- url     : https://prove2.me/submissions/de6c266b-92ff-4e87-9ddc-ea98e3cc1a28

import Mathlib
import Definitions.hex_b1.hex_4b.Def_Formalism_LocalToGlobal_Columns_BrzColLatOneLattice
import Definitions.hex_81.hex_52.Def_Formalism_LocalToGlobal_Columns_BzdConjTTranspose
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_5d.hex_b7.Thm_Formalism_HN_rerealize
import Theorems.hex_eb.hex_01.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_dual_numbers


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLattices.TraceIntegrality Formalism.HermitianLatticesTheory
namespace Formalism.L2.Col
theorem _root_.solution {K : Type} [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K] (A : HLat K) (hG : A.Good)
    (hr : 0 < A.rank) (L' : Submodule (𝓞 K) A.V) (hL' : L'.FG) (ψ : A.V →ₗ[K] Module.Dual K A.V) (hψ : Function.Injective ψ)
    (hmap : L'.map (ψ.restrictScalars (𝓞 K)) = A.dualL)
    (hnorm : ∀ v x, Formalism.HermitianLatticesTheory.normAt A.dualB A.dualX v (ψ x) = Formalism.HermitianLatticesTheory.normAt A.b A.X v x) :
    (withL A L').mu = -A.mu := by
  have hX'' : ∀ v, IsUnit (A.dualX v).det := fun v => by
    show IsUnit (((A.X v).transpose)⁻¹).det
    rw [Matrix.det_nonsing_inv, Matrix.det_transpose]
    exact (hG.1 v).ringInverse
  obtain ⟨-, -, h3, -, -, -, -⟩ := Formalism.HN.rerealize K A.V A.ι (Module.Dual K A.V) A.ι A.b A.X A.dualB A.dualX ψ hG.1 hX''
    hψ hnorm L' hL'
  rw [hmap] at h3
  have hd := (dual_numbers K A hG hr).1
  rw [← hd]
  show Formalism.HN.muDef A.b A.X L' = Formalism.HN.muDef A.dualB A.dualX A.dualL
  unfold Formalism.HN.muDef
  rw [h3]
end Formalism.L2.Col
