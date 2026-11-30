-- Prove2me | solution 1 for UpperTheory.V.AlgebraTools.Conn.cohen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:05:00.658887+00:00
-- url     : https://prove2.me/submissions/a91db0f7-a483-438f-a302-415632eea8c3

import Definitions.hex_e3.hex_47.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_IsLocalHom
import Definitions.hex_82.hex_a8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_InjOfFinite
import Definitions.hex_d4.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_ClQuot
import Mathlib
import Definitions.hex_4f.hex_7e.Def_ReciprocityTheory_CommutativeAlgebra_ChainConnInDim
import Definitions.hex_ba.hex_4d.Def_ReciprocityTheory_CommutativeAlgebra_SaturatedChains_IsSaturatedChain
import Definitions.hex_dd.hex_23.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_ConnectedPrimeFields_IsWeaklyRegularPairModOneLeft
import Definitions.hex_7d.hex_ee.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_ConnectedPrimeFields_PsBase
import Definitions.hex_63.hex_e0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_ConnectedPrimeFields_DvrBase
import Definitions.hex_4a.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_ConnectedPrimeFields_Cohen
import Theorems.hex_4e.hex_d7.Thm_UpperTheory_V_AlgebraTools_Conn_dvrBase
import Theorems.hex_a7.hex_ee.Thm_UpperTheory_V_AlgebraTools_Conn_isBase_field
import Theorems.hex_26.hex_a7.Thm_UpperTheory_V_AlgebraTools_Conn_psBase
import Theorems.hex_e6.hex_76.Thm_UpperTheory_V_CA_cl_nn
import Theorems.hex_2a.hex_ef.Thm_UpperTheory_V_CA_cl_quot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V.AlgebraTools.Conn
namespace UpperTheory.V.AlgebraTools.Conn
theorem _root_.solution :
    ∀ {O R : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
      [CommRing R] [IsLocalRing R] [Algebra O R], UpperTheory.V.CA.IsCL O R → CohenType R := by
  intro O R _ _ _ _ _ _ _ h p hp
  haveI : IsDomain (R ⧸ p) := Ideal.Quotient.isDomain p
  haveI : IsLocalRing (R ⧸ p) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk p) Ideal.Quotient.mk_surjective
  have hS : UpperTheory.V.CA.IsCL O (R ⧸ p) :=
    UpperTheory.V.CA.cl_quot O R (R ⧸ p) (Ideal.Quotient.mkₐ O p) (Ideal.Quotient.mkₐ_surjective O p) h
  obtain ⟨h1, h2⟩ := UpperTheory.V.CA.cl_nn O (R ⧸ p) hS
  by_cases hi : Function.Injective (algebraMap O (R ⧸ p))
  · obtain ⟨d, φ, hφ, hf, -, -⟩ := h1 hi
    exact ⟨MvPowerSeries (Fin d) O, inferInstance, inferInstance, φ.toRingHom,
      psBase O (dvrBase O) d, hφ, hf⟩
  · obtain ⟨d, φ, hφ, hf, -, -⟩ := h2 hi
    exact ⟨MvPowerSeries (Fin d) (ResidueField O), inferInstance, inferInstance, φ.toRingHom,
      psBase (ResidueField O) (isBase_field _) d, hφ, hf⟩
end UpperTheory.V.AlgebraTools.Conn
