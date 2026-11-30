-- Prove2me | Theorems.hex_17.hex_c5.Thm_ModularCurve_toricFrobeniusHecke_of_le
-- name    : ModularCurve.toricFrobeniusHecke_of_le
-- status  : Proved
-- author  : @pitimespi
-- created : 2026-10-26T16:56:34.737025+00:00
-- url     : https://prove2.me/theorems/17c5d9a6-eab9-481c-87c1-c8a32a9c5806
-- title:
--   Hecke Frobenius property passes to submodules
-- statement:
--   Let $\mathcal{T}$ and $U$ be Hecke submodules of $J_0(Nq)$. If $\mathcal{T}$ has the Hecke Frobenius property at a prime $q$ and $U \le \mathcal{T}$, then $U$ has the Hecke Frobenius property at $q$.
-- source:
--   Derived from the toric monodromy argument for ModularCurve.toricFrobeniusHecke_toricMonodromyPart_jZero in the Fermat's Last Theorem formalization (prove2me workspace).

import Mathlib
import Definitions.hex_49.hex_37.Def_AlgebraicCurve_BaseChangeGalois
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup
import Definitions.hex_cf.hex_38.Def_AlgebraicCurve_DivisorPushPull
import Definitions.hex_a1.hex_ca.Def_EllipticCurve_FrobeniusTrace
import Definitions.hex_5d.hex_da.Def_FLTPrelim_FreyPackage
import Definitions.hex_35.hex_2c.Def_FLTPrelim_GaloisRep
import Definitions.hex_2f.hex_67.Def_FLTPrelim_Ramification
import Definitions.hex_6e.hex_ec.Def_HeckeGalois_EichlerShimura
import Definitions.hex_6a.hex_da.Def_Isogeny_ConditionalCurrency
import Definitions.hex_c3.hex_f0.Def_ModularCurve_ArithmeticGalois
import Definitions.hex_dd.hex_51.Def_ModularCurve_DeligneRapoport
import Definitions.hex_3e.hex_e9.Def_ModularCurve_HeckeOperator
import Definitions.hex_df.hex_67.Def_ModularCurve_LaurentCoeff
import Definitions.hex_1c.hex_22.Def_ModularCurve_MazurPrincipleCore
import Definitions.hex_5f.hex_96.Def_ModularCurve_ToricDescentData
import Definitions.hex_23.hex_b2.Def_ModularCurve_X0
import Definitions.hex_5a.hex_1e.Def_WeierstrassCurve_GenusOnePic0

namespace ModularCurve
theorem toricFrobeniusHecke_of_le (N q : ℕ) [NeZero N] [NeZero q] (hq : q.Prime)
    (frob : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    [Module ModularCurve.HeckeAlg (ModularCurve.JZero (N * q))]
    (𝒯 U : Submodule ModularCurve.HeckeAlg (ModularCurve.JZero (N * q)))
    (hhecke : ModularCurve.ToricFrobeniusHecke ⟨q, hq⟩ frob 𝒯) (hle : U ≤ 𝒯) :
    ModularCurve.ToricFrobeniusHecke ⟨q, hq⟩ frob U := by sorry
end ModularCurve
