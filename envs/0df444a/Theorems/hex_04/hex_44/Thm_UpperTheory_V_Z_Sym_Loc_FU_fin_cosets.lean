-- Prove2me | Theorems.hex_04.hex_44.Thm_UpperTheory_V_Z_Sym_Loc_FU_fin_cosets
-- name    : UpperTheory.V.Z.Sym.Loc.FU.fin_cosets
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:24:40.471587+00:00
-- url     : https://prove2.me/theorems/044472eb-a6ee-5340-a3ab-0f74fbe2b9a2
-- title:
--   FU: fin cosets
-- statement:
--   The FU construction uses the fin cosets property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/LocalHermitianForms/ScalingExistence/ExistsScale.lean#L50-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/LocalHermitianForms/ScalingExistence/ExistsScale.lean#L50-L129

import Definitions.hex_c7.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_CintIdx
import Definitions.hex_18.hex_96.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_Descent
import Definitions.hex_7a.hex_2f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_SqrtO
import Definitions.hex_11.hex_ae.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_ScalingExistence_ExistsScale
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open QuadraticAlgebra UpperTheory.V.Z.Sym
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Loc.FU
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] {Δ τ : K}

theorem UpperTheory.V.Z.Sym.Loc.FU.fin_cosets (h : IsLoc O Δ) {N : O} (hN : N ≠ 0) :
    ∃ s : Finset (U3 Δ), ∀ x : U3 Δ, (∀ i j, IsIntegral O (N • (x : Matrix (Fin 3) (Fin 3) (Lsq K Δ)) i j)) →
      ∃ x' ∈ s, ∃ k ∈ KU O Δ, x = x' * k := by sorry
