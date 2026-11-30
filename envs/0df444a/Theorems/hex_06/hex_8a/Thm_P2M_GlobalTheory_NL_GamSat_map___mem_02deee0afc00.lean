-- Prove2me | Theorems.hex_06.hex_8a.Thm_P2M_GlobalTheory_NL_GamSat_map___mem_02deee0afc00
-- name    : P2M_GlobalTheory_NL_GamSat_map___mem_02deee0afc00
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T22:48:08.586432+00:00
-- url     : https://prove2.me/theorems/068a3f80-7da0-5096-a4c1-e625419d1505
-- title:
--   P2 M Global Theory NL Gam Sat map   mem 02deee0afc00: P2 M Global Theory NL Gam Sat map   mem 02deee0afc00
-- statement:
--   The P2 M Global Theory NL Gam Sat map   mem 02deee0afc00 construction uses the P2 M Global Theory NL Gam Sat map   mem 02deee0afc00 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachSaturationGammaStableAndSubOneMemPiSmul.lean#L38-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachSaturationGammaStableAndSubOneMemPiSmul.lean#L38-L43

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_78.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSatMOfSmul
import Definitions.hex_fa.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachSaturationGammaStableAndSubOneMemPiSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.GamSat
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)

theorem P2M_GlobalTheory_NL_GamSat_map___mem_02deee0afc00 {T₁ T₂ : LocLat G Qp LL O} (π : LatHom T₁.L T₂.L) :
    ∀ y ∈ (W.N T₁).map (mapA W π), W.γ T₂ y ∈ (W.N T₁).map (mapA W π) := by sorry

alias «GlobalTheory».«NL».«GamSat».«map_γ_mem» := P2M_GlobalTheory_NL_GamSat_map___mem_02deee0afc00
