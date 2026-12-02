-- Prove2me | solution 1 for Formalism.L2.DIV.smul_mem_locP_iff_of_notMem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T10:54:38.201055+00:00
-- url     : https://prove2.me/submissions/637de085-7a60-446b-9de3-719a5fb0d57e

import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_21.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanLocalIff
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Theorems.hex_6a.hex_57.Thm_Formalism_L2_DIV_smul_mem_localized_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix Pointwise
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] {n : ℕ}
local notation "Ow" => Formalism.L2.Col.Ow
namespace Formalism.L2.DIV
theorem _root_.solution {σ : Type} (w : HeightOneSpectrum (𝓞 K)) (L : Submodule (𝓞 K) (MvPolynomial σ K))
    {s : 𝓞 K} (hs : s ∉ w.asIdeal) (x : MvPolynomial σ K) :
    s • x ∈ Formalism.HermitianLatticesTheory.localization₂ w.asIdeal L ↔ x ∈ Formalism.HermitianLatticesTheory.localization₂ w.asIdeal L :=
  smul_mem_localized_iff w L hs x
end Formalism.L2.DIV
