-- Prove2me | Theorems.hex_28.hex_7d.Thm_GlobalTheory_DiscAutLenOne_cond_iff
-- name    : GlobalTheory.DiscAutLenOne.cond_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T00:59:06.602833+00:00
-- url     : https://prove2.me/theorems/287da10c-218f-5073-93fb-0aac63ef0bc3
-- title:
--   Disc Aut Len One: cond iff
-- statement:
--   The Disc Aut Len One construction uses the cond iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DiscriminantModuleIsometriesEqNormOneResidues.lean#L119-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DiscriminantModuleIsometriesEqNormOneResidues.lean#L119-L185

import Mathlib
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_b8.hex_6c.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_SiegelMassRatioOfLI
import Definitions.hex_df.hex_2a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_AlphaDiscriminantHolds
import Definitions.hex_04.hex_31.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_JordanSplittingExists
import Definitions.hex_8c.hex_66.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_DiscEquiv
import Definitions.hex_cf.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_FibreCountingDataFurther
import Definitions.hex_33.hex_ed.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_NormOneMkIff
import Definitions.hex_5e.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DiscriminantModuleIsometriesEqNormOneResidues
import Theorems.hex_68.hex_4e.Thm_Formalism_HermitianLattices_Ext_L3_NormOneGroup_cond_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.Mass Formalism.HermitianLatticesTheory Formalism.HermitianLattices.Ext.L3 Formalism.L2.SG.Pf.Cnt
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.DiscAutLenOne
open Formalism.L2.SG.Pf.G2 Formalism.L2.SG.Pf.fibreCountingData
variable {K F V : Type} [Field K] [NumberField K] [StarRing K] [Field F] [NumberField F] [Algebra F K]
  [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
local notation "ι" => algebraMap (𝓞 F) (𝓞 K)
local notation "jK" => algebraMap (𝓞 K) K
variable {h : V →ₗ⋆[K] V →ₗ[K] K} {L : Submodule (𝓞 K) V} {𝔭 : Ideal (𝓞 F)} {m : ℕ}
  {b : Fin m → V} {a : Fin m → 𝓞 F}

theorem GlobalTheory.DiscAutLenOne.cond_iff (J : JD h L 𝔭 b a) {i : Fin m} (hi : vF 𝔭 (a i) = 1)
    (hj : ∀ j, j ≠ i → vF 𝔭 (a j) = 0) (c : 𝓞 K) :
    (∀ x y x' y' : ↥(locF 𝔭 (dualIn h ⊤ L)),
      (Submodule.Quotient.mk x' : DiscMod h ⊤ L 𝔭) =
        algebraMap (𝓞 K) (Module.End (𝓞 K) (DiscMod h ⊤ L 𝔭)) c (Submodule.Quotient.mk x) →
      (Submodule.Quotient.mk y' : DiscMod h ⊤ L 𝔭) =
        algebraMap (𝓞 K) (Module.End (𝓞 K) (DiscMod h ⊤ L 𝔭)) c (Submodule.Quotient.mk y) →
      h (x' : V) (y' : V) - h (x : V) (y : V) ∈ locF 𝔭 (1 : Submodule (𝓞 K) K)) ↔
      conjO K c * c - 1 ∈ extP K 𝔭 ^ 1 := by sorry
