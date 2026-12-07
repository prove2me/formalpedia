-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TiArch.infEmb_fst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:53:33.323165+00:00
-- url     : https://prove2.me/submissions/3fa6a75c-4d5f-4058-a6f3-fbdf98bb72a3

import Mathlib
import Definitions.hex_77.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CstD
import Definitions.hex_65.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchSmoothCompTransposeInv
import Theorems.hex_51.hex_7f.Thm_GroundTheory_Automorphic_AutomorphicForm_prodEquiv_infEmb
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open Ad3.R (G2 Jd md Dt KA Set0 Coord LInv pt dia2 pri)
open GlobalTheory.CompanionTheory.UnfoldingAlt
open scoped NumberField.AdeleRing ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TiArch
open scoped ContDiff
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GlobalTheory.CompanionTheory.TiArch
theorem _root_.solution (y : archGroup K n) (a b : Fin n) :
    InfiniteAdeleRing.ringEquiv_mixedSpace K ((infEmb K n y) a b).1 =
      (show Matrix (Fin n) (Fin n) (mixedEmbedding.mixedSpace K) from ((y : (ArchMatrix K n)ˣ) : ArchMatrix K n)) a b := by
  have h1 : ((infEmb K n y) a b).1 = ((archEquiv K n).symm y) a b := by
    have := congrArg (fun p => (p.1 : Matrix (Fin n) (Fin n) (InfiniteAdeleRing K)) a b) (prodEquiv_infEmb y)
    exact this
  rw [h1]
  obtain ⟨z, rfl⟩ := (archEquiv K n).surjective y
  rw [ContinuousMulEquiv.symm_apply_apply]
  rfl
end GlobalTheory.CompanionTheory.TiArch
