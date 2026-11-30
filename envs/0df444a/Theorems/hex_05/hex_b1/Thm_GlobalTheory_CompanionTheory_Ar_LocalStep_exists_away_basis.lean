-- Prove2me | Theorems.hex_05.hex_b1.Thm_GlobalTheory_CompanionTheory_Ar_LocalStep_exists_away_basis
-- name    : GlobalTheory.CompanionTheory.Ar.LocalStep.exists_away_basis
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:08:51.916842+00:00
-- url     : https://prove2.me/theorems/05b17d88-95f2-5ac2-afbf-275b59dcedb0
-- title:
--   Local Step: exists away basis
-- statement:
--   The Local Step construction uses the exists away basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/KaehlerRankLocalizationBound.lean#L9-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/KaehlerRankLocalizationBound.lean#L9-L59

import Mathlib
import Definitions.hex_70.hex_06.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AdjoinInverseIsLocalizationAwayStatement
import Definitions.hex_e3.hex_40.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalizationKaehlerPrimeIdealStatement
import Definitions.hex_c1.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_KaehlerBasisTowerStatement
import Definitions.hex_dd.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_KaehlerFinrankFractionFieldStatement
import Definitions.hex_00.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_KaehlerRankLocalizationBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LocalStep

theorem GlobalTheory.CompanionTheory.Ar.LocalStep.exists_away_basis (S T K L : Type) [CommRing S] [CommRing T] [Field K] [Field L] [Algebra S T] [Algebra S K]
    [Algebra S L] [Algebra T L] [Algebra K L] [IsScalarTower S T L] [IsScalarTower S K L]
    [IsFractionRing S K] [IsFractionRing T L] [Algebra ℚ S] [Algebra.Smooth S T] [Algebra.Smooth ℚ S]
    (e r : ℕ) (hr : Module.finrank L (KaehlerDifferential K L) = r) (z : Fin e → S)
    (hli : LinearIndependent S (fun i => KaehlerDifferential.D ℚ S (z i)))
    (hsp : Submodule.span S (Set.range fun i => KaehlerDifferential.D ℚ S (z i)) = ⊤)
    (P : Ideal T) [P.IsPrime] :
    ∃ g : T, g ∉ P ∧ ∀ (T' : Type) [CommRing T'] [IsDomain T'] [Algebra T T'] [IsLocalization.Away g T']
      [Algebra ℚ T'] [Algebra T' L] [IsScalarTower T T' L],
      Algebra.Smooth ℚ T' ∧ ∃ z' : Fin (e + r) → T',
        (∀ i, z' (Fin.castAdd r i) = algebraMap T T' (algebraMap S T (z i))) ∧
        LinearIndependent T' (fun i => KaehlerDifferential.D ℚ T' (z' i)) ∧
        Submodule.span T' (Set.range fun i => KaehlerDifferential.D ℚ T' (z' i)) = ⊤ := by sorry
