-- Prove2me | Theorems.hex_39.hex_bd.Thm_Formalism_L2_DIV_BlockDat_tt_eta
-- name    : Formalism.L2.DIV.BlockDat.tt_eta
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T09:42:30.378549+00:00
-- url     : https://prove2.me/theorems/39bdaa63-a27e-5f31-b053-388a5d42a98e
-- title:
--   Block Dat: tt eta
-- statement:
--   The Block Dat construction uses the tt eta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/LiftLatLemmas.lean#L1065-L1099
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/LiftLatLemmas.lean#L1065-L1099

import Mathlib
import Definitions.hex_dd.hex_d9.Def_Formalism_LocalToGlobal_Divisibility_LiftLat
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_a1.hex_60.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ConjugateWeightLatticeOfGeneral
import Definitions.hex_33.hex_5b.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_CommutingTwist
import Definitions.hex_dc.hex_f7.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ClassSumDualGeOfFamily
import Definitions.hex_78.hex_6c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IndexBasic
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_4e.hex_83.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_RamBasic
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.L2.Indef
open Formalism.L2.DIV.BlockDat
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
  {B : BlockDat K G Pl0} {ℓ : Lvl K G} {Z : Submodule K B.S.Forms} {v0 : InfinitePlace K} {s : ℕ}

theorem Formalism.L2.DIV.BlockDat.tt_eta (h : BlockHyp B ℓ v0 s) (hZ : B.Z0 ℓ Z = ⊤) (N : ℕ) (hN : 0 < N)
    (ha : ∀ y ∈ B.S.lvlNab B.r ℓ.P ℓ.ψ,
      (N : K) • (B.vProj ℓ).mulVec ((B.S.lvlE B.r ℓ.P ℓ.ψ).mulVec y) ∈ B.S.nabLat)
    (hb : ∀ u : Fin B.S.dim → K, (B.vProj ℓ).mulVec u = u → (N : K) • u ∈ B.S.nabLat →
      ∃ y ∈ B.S.lvlNab B.r ℓ.P ℓ.ψ, (B.vProj ℓ).mulVec ((B.S.lvlE B.r ℓ.P ℓ.ψ).mulVec y) = u)
    (w : HeightOneSpectrum (𝓞 K)) : (B.etaW ℓ Z w : ℤ) = (B.dZ ℓ Z : ℤ) * vw w (N : K) := by sorry
