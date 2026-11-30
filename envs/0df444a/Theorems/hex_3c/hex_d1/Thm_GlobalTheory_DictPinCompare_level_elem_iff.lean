-- Prove2me | Theorems.hex_3c.hex_d1.Thm_GlobalTheory_DictPinCompare_level_elem_iff
-- name    : GlobalTheory.DictPinCompare.level_elem_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-24T14:18:57.197061+00:00
-- url     : https://prove2.me/theorems/3cd1ea9d-e876-41b9-add2-a50b8b72bc86
-- title:
--   Dict Pin Compare: level elem iff
-- statement:
--   The Dict Pin Compare construction uses the level elem iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/OrthogonalFrameIff.lean#L445-L478
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/OrthogonalFrameIff.lean#L445-L478

import Mathlib
import Definitions.hex_65.hex_ac.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_LatticeEmbeddingHalf
import Definitions.hex_90.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicCompletionRationalPointsAndApproximation
import Definitions.hex_4c.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLatticeRationalVectorsInAdelicTranslate
import Definitions.hex_29.hex_81.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CramerMemAdelicCompletionOfElementSet
import Definitions.hex_15.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_InfAdeleTensorBijective
import Definitions.hex_bd.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_OrthogonalFrameIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DictPinCompare
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicLatticeBase (Fin𝔸 Inf𝔸 toFin latAd latBase CongrAt half IsLatEmb crd vec IsModelOf IsOrthoFrame IsArchAt
  IsRatUnitary ratTo LatMark IsMarkStab IsLevelStab IsDictOf IsFamilyOf unitaryOver AdelicU AdPinU)
open scoped TensorProduct nonZeroDivisors Matrix
variable {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra F E]
  {W : Type} [AddCommGroup W] [Module E W] [Module (𝓞 E) W] [IsScalarTower (𝓞 E) E W] {n r : ℕ}
  (fr : Module.Basis (Fin n) E W) (hT : W →ₛₗ[conjHom E] W →ₗ[E] E) (L0 : Submodule (𝓞 E) W)
  (AA : FractionalIdeal (𝓞 E)⁰ E) (xi0 : E) {G : Type} [Group G]
  (infHom : G →* GL (Fin n) (Inf𝔸 F ⊗[F] E)) (finHom : G →* GL (Fin n) (Fin𝔸 F ⊗[F] E)) (GQ GfC : Subgroup G)

theorem GlobalTheory.DictPinCompare.level_elem_iff {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H} (l : Level H) (hfg : L0.FG)
    (hsp : Submodule.span E (L0 : Set W) = ⊤) (hA : AA ≠ 0) (ι : Dw.La →ₗ[𝓞 E] W)
    (hι : LinearMap.range ι = latBase L0 (AA : Submodule (𝓞 E) E)) (cj : E ≃ₐ[F] E)
    (k : GL (Fin n) (Fin𝔸 F ⊗[F] E)) (hdet : k.1.det * GlobalTheory.AdLat.sg (Fin𝔸 F) cj k.1.det = 1) :
    FixesHalf fr L0 k.1 l.M (l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E)) ↔
      latAd F fr L0 (AA : Submodule (𝓞 E) E) k = latAd F fr L0 (AA : Submodule (𝓞 E) E) 1 ∧
        ∀ a ∈ half Dw l, CongrAt F fr L0 (AA : Submodule (𝓞 E) E) l.M k (ι a) (ι a) := by sorry
