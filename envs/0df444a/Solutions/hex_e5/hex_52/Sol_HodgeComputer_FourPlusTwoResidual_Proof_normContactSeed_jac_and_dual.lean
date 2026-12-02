-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.normContactSeed_jac_and_dual
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T15:56:38.003957+00:00
-- url     : https://prove2.me/submissions/90ba2f96-85b3-41e9-a7b3-af7cb53517cb

import Definitions.hex_de.hex_15.Def_HodgeComputerFPT_NormContactSeedChecker

set_option autoImplicit false

namespace FptNormContactSeed

open MvPolynomial FptMonomials PolynomialEncoding.PolynomialDigits

private def seedJacInvRowPacked (i : Fin 44) : ℕ :=
  match i.val with
  | 0 => 5
  | 1 => 13057587319320978001003536560095185928
  | 2 => 3130982130617610804435171533335847965
  | 3 => 12137761509573371768433187693810791948
  | 4 => 451138270198921755312416142438897968
  | 5 => 9844132089345703658250308418581325295
  | 6 => 14601116677972663258270699260637500365
  | 7 => 6255578892096121257458130881794644722
  | 8 => 3887032509625277724389767456587809620
  | 9 => 1321263189563848210901929439687418122
  | 10 => 4027286987181818364871293059850991180
  | 11 => 5862650383807960681012414263134221811
  | 12 => 14893316595445841564558247881619287729
  | 13 => 13636119120676647136875390520152857082
  | 14 => 9279311744114970435932076943169060288
  | 15 => 4216855399198276636382704422507879820
  | 16 => 2611228274562287561337617551622760563
  | 17 => 2820034609720661303574774497485231276
  | 18 => 3887032509625277915970998837154224021
  | 19 => 8815997321788962439040041121423850781
  | 20 => 280354727781164629434683155086507366
  | 21 => 15217143540966903089716038509617724908
  | 22 => 11025755571309910299052686199818568232
  | 23 => 7875162152843988003091395704394332109
  | 24 => 7152002649181032134911186904554089485
  | 25 => 11648263548545554659822910386943574694
  | 26 => 7182972366206527574953933899799489455
  | 27 => 6458997100263214091847680183998271928
  | 28 => 4587156206555959864039698253066415634
  | 29 => 14817257740893462898102835227252457206
  | 30 => 8319845881198377764736007290013788673
  | 31 => 8796416815094410479711302514907677080
  | 32 => 14322127151520995560777108816485567022
  | 33 => 12898982974864212543218055014924291861
  | 34 => 4274479550011348325378012245132826822
  | 35 => 13299532061041197696039167953052259625
  | 36 => 11609649438285123717599757425376452202
  | 37 => 8688192645560790096459085162512132026
  | 38 => 14341039367052867047233757021390313853
  | 39 => 5354200707675819852520671657098940839
  | 40 => 7171395026271811523617427266424388471
  | 41 => 8828338038924355828638411838309168880
  | 42 => 7336331579397801809274859584771375417
  | 43 => 6942122964259503029349794260601281415
  | _ => 0

private def seedJacInvNat (i j : Fin 44) : ℕ := (seedJacInvRowPacked i / 7 ^ j.val) % 7

def seedJacInvMod7 : Matrix (Fin 44) (Fin 44) (ZMod 7) := fun i j => (seedJacInvNat i j : ZMod 7)

def seedJacPivRowsNat (i : Fin 44) : List (Fin 44 × ℕ) :=
  match i.val / 16 with
    | 0 => match i.val % 16 with | 0 => [(⟨0, by omega⟩, 3)] | 1 => [(⟨0, by omega⟩, 1), (⟨1, by omega⟩, 3), (⟨5, by omega⟩, 1), (⟨10, by omega⟩, 1), (⟨37, by omega⟩, 5)] | 2 => [(⟨0, by omega⟩, 1), (⟨1, by omega⟩, 1), (⟨2, by omega⟩, 3), (⟨5, by omega⟩, 6), (⟨6, by omega⟩, 1), (⟨11, by omega⟩, 1), (⟨38, by omega⟩, 5)] | 3 => [(⟨0, by omega⟩, 2), (⟨1, by omega⟩, 1), (⟨2, by omega⟩, 1), (⟨5, by omega⟩, 6), (⟨6, by omega⟩, 6), (⟨7, by omega⟩, 1), (⟨12, by omega⟩, 1), (⟨39, by omega⟩, 5)] | 4 => [(⟨0, by omega⟩, 5), (⟨1, by omega⟩, 2), (⟨2, by omega⟩, 1), (⟨5, by omega⟩, 1), (⟨6, by omega⟩, 6), (⟨7, by omega⟩, 6), (⟨13, by omega⟩, 1), (⟨40, by omega⟩, 5)] | 5 => [(⟨1, by omega⟩, 5), (⟨2, by omega⟩, 2), (⟨6, by omega⟩, 1), (⟨7, by omega⟩, 6), (⟨14, by omega⟩, 1)] | 6 => [(⟨2, by omega⟩, 5), (⟨7, by omega⟩, 1)] | 7 => [(⟨0, by omega⟩, 5), (⟨3, by omega⟩, 3), (⟨29, by omega⟩, 2), (⟨37, by omega⟩, 5)] | 8 => [(⟨0, by omega⟩, 2), (⟨1, by omega⟩, 5), (⟨3, by omega⟩, 1), (⟨5, by omega⟩, 1), (⟨8, by omega⟩, 1), (⟨15, by omega⟩, 1), (⟨29, by omega⟩, 2), (⟨30, by omega⟩, 2), (⟨37, by omega⟩, 5), (⟨38, by omega⟩, 5), (⟨41, by omega⟩, 5)] | 9 => [(⟨0, by omega⟩, 3), (⟨1, by omega⟩, 2), (⟨2, by omega⟩, 5), (⟨3, by omega⟩, 1), (⟨5, by omega⟩, 6), (⟨6, by omega⟩, 1), (⟨8, by omega⟩, 6), (⟨16, by omega⟩, 1), (⟨30, by omega⟩, 2), (⟨31, by omega⟩, 2), (⟨38, by omega⟩, 5), (⟨39, by omega⟩, 5), (⟨42, by omega⟩, 5)] | 10 => [(⟨1, by omega⟩, 3), (⟨2, by omega⟩, 2), (⟨3, by omega⟩, 2), (⟨6, by omega⟩, 6), (⟨7, by omega⟩, 1), (⟨8, by omega⟩, 6), (⟨17, by omega⟩, 1), (⟨31, by omega⟩, 2), (⟨39, by omega⟩, 5), (⟨40, by omega⟩, 5)] | 11 => [(⟨2, by omega⟩, 3), (⟨3, by omega⟩, 5), (⟨7, by omega⟩, 6), (⟨8, by omega⟩, 1), (⟨40, by omega⟩, 5)] | 12 => [(⟨0, by omega⟩, 5), (⟨3, by omega⟩, 5), (⟨5, by omega⟩, 1), (⟨29, by omega⟩, 5), (⟨32, by omega⟩, 2), (⟨41, by omega⟩, 5)] | 13 => [(⟨1, by omega⟩, 5), (⟨3, by omega⟩, 2), (⟨6, by omega⟩, 1), (⟨8, by omega⟩, 1), (⟨18, by omega⟩, 1), (⟨30, by omega⟩, 5), (⟨32, by omega⟩, 2), (⟨41, by omega⟩, 5), (⟨42, by omega⟩, 5)] | 14 => [(⟨2, by omega⟩, 5), (⟨3, by omega⟩, 3), (⟨7, by omega⟩, 1), (⟨8, by omega⟩, 6), (⟨31, by omega⟩, 5), (⟨42, by omega⟩, 5)] | 15 => [(⟨3, by omega⟩, 5), (⟨8, by omega⟩, 1), (⟨32, by omega⟩, 5)] | _ => []
    | 1 => match i.val % 16 with | 0 => [(⟨5, by omega⟩, 6), (⟨10, by omega⟩, 1), (⟨33, by omega⟩, 2)] | 1 => [(⟨6, by omega⟩, 6), (⟨11, by omega⟩, 1), (⟨19, by omega⟩, 1), (⟨29, by omega⟩, 5), (⟨33, by omega⟩, 2), (⟨34, by omega⟩, 2)] | 2 => [(⟨5, by omega⟩, 1), (⟨7, by omega⟩, 6), (⟨12, by omega⟩, 1), (⟨20, by omega⟩, 1), (⟨29, by omega⟩, 2), (⟨30, by omega⟩, 5), (⟨34, by omega⟩, 2), (⟨35, by omega⟩, 2)] | 3 => [(⟨6, by omega⟩, 1), (⟨13, by omega⟩, 1), (⟨21, by omega⟩, 1), (⟨30, by omega⟩, 2), (⟨31, by omega⟩, 5), (⟨35, by omega⟩, 2)] | 4 => [(⟨7, by omega⟩, 1), (⟨14, by omega⟩, 1), (⟨31, by omega⟩, 2)] | 5 => [(⟨5, by omega⟩, 6), (⟨8, by omega⟩, 6), (⟨15, by omega⟩, 1), (⟨33, by omega⟩, 5)] | 6 => [(⟨6, by omega⟩, 6), (⟨16, by omega⟩, 1), (⟨22, by omega⟩, 1), (⟨32, by omega⟩, 5), (⟨34, by omega⟩, 5)] | 7 => [(⟨7, by omega⟩, 6), (⟨8, by omega⟩, 1), (⟨17, by omega⟩, 1), (⟨32, by omega⟩, 2), (⟨35, by omega⟩, 5)] | 8 => [(⟨8, by omega⟩, 6), (⟨18, by omega⟩, 1)] | 9 => [(⟨0, by omega⟩, 6), (⟨4, by omega⟩, 3), (⟨10, by omega⟩, 6), (⟨37, by omega⟩, 5)] | 10 => [(⟨0, by omega⟩, 1), (⟨1, by omega⟩, 6), (⟨4, by omega⟩, 1), (⟨5, by omega⟩, 1), (⟨9, by omega⟩, 1), (⟨11, by omega⟩, 6), (⟨23, by omega⟩, 1), (⟨33, by omega⟩, 5), (⟨37, by omega⟩, 5), (⟨38, by omega⟩, 5)] | 11 => [(⟨0, by omega⟩, 5), (⟨1, by omega⟩, 1), (⟨2, by omega⟩, 6), (⟨4, by omega⟩, 1), (⟨6, by omega⟩, 1), (⟨9, by omega⟩, 6), (⟨12, by omega⟩, 6), (⟨24, by omega⟩, 1), (⟨33, by omega⟩, 2), (⟨34, by omega⟩, 5), (⟨38, by omega⟩, 5), (⟨39, by omega⟩, 5), (⟨43, by omega⟩, 5)] | 12 => [(⟨1, by omega⟩, 5), (⟨2, by omega⟩, 1), (⟨4, by omega⟩, 2), (⟨7, by omega⟩, 1), (⟨9, by omega⟩, 6), (⟨13, by omega⟩, 6), (⟨25, by omega⟩, 1), (⟨34, by omega⟩, 2), (⟨35, by omega⟩, 5), (⟨39, by omega⟩, 5), (⟨40, by omega⟩, 5)] | 13 => [(⟨2, by omega⟩, 5), (⟨4, by omega⟩, 5), (⟨9, by omega⟩, 1), (⟨14, by omega⟩, 6), (⟨35, by omega⟩, 2), (⟨40, by omega⟩, 5)] | 14 => [(⟨0, by omega⟩, 5), (⟨3, by omega⟩, 6), (⟨4, by omega⟩, 5), (⟨5, by omega⟩, 6), (⟨15, by omega⟩, 6), (⟨19, by omega⟩, 1), (⟨41, by omega⟩, 5)] | 15 => [(⟨1, by omega⟩, 5), (⟨3, by omega⟩, 1), (⟨4, by omega⟩, 2), (⟨6, by omega⟩, 6), (⟨8, by omega⟩, 1), (⟨9, by omega⟩, 1), (⟨16, by omega⟩, 6), (⟨20, by omega⟩, 1), (⟨26, by omega⟩, 1), (⟨41, by omega⟩, 5), (⟨42, by omega⟩, 5), (⟨43, by omega⟩, 5)] | _ => []
    | 2 => match i.val % 16 with | 0 => [(⟨2, by omega⟩, 5), (⟨3, by omega⟩, 5), (⟨4, by omega⟩, 3), (⟨7, by omega⟩, 6), (⟨9, by omega⟩, 6), (⟨17, by omega⟩, 6), (⟨21, by omega⟩, 1), (⟨42, by omega⟩, 5), (⟨43, by omega⟩, 5)] | 1 => [(⟨3, by omega⟩, 5), (⟨4, by omega⟩, 5), (⟨8, by omega⟩, 6), (⟨9, by omega⟩, 1), (⟨18, by omega⟩, 6), (⟨22, by omega⟩, 1)] | 2 => [(⟨9, by omega⟩, 6), (⟨19, by omega⟩, 6), (⟨23, by omega⟩, 1), (⟨29, by omega⟩, 2), (⟨36, by omega⟩, 2)] | 3 => [(⟨20, by omega⟩, 6), (⟨24, by omega⟩, 1), (⟨27, by omega⟩, 1), (⟨30, by omega⟩, 2), (⟨36, by omega⟩, 2)] | 4 => [(⟨9, by omega⟩, 1), (⟨21, by omega⟩, 6), (⟨25, by omega⟩, 1), (⟨31, by omega⟩, 2)] | 5 => [(⟨9, by omega⟩, 6), (⟨22, by omega⟩, 6), (⟨26, by omega⟩, 1), (⟨32, by omega⟩, 2), (⟨36, by omega⟩, 5)] | 6 => [(⟨0, by omega⟩, 3), (⟨4, by omega⟩, 6), (⟨23, by omega⟩, 6), (⟨33, by omega⟩, 2)] | 7 => [(⟨1, by omega⟩, 3), (⟨4, by omega⟩, 1), (⟨9, by omega⟩, 1), (⟨24, by omega⟩, 6), (⟨28, by omega⟩, 1), (⟨34, by omega⟩, 2), (⟨36, by omega⟩, 5), (⟨43, by omega⟩, 5)] | 8 => [(⟨2, by omega⟩, 3), (⟨4, by omega⟩, 5), (⟨25, by omega⟩, 6), (⟨35, by omega⟩, 2), (⟨36, by omega⟩, 2), (⟨43, by omega⟩, 5)] | 9 => [(⟨3, by omega⟩, 3), (⟨4, by omega⟩, 5), (⟨9, by omega⟩, 6), (⟨26, by omega⟩, 6), (⟨27, by omega⟩, 1)] | 10 => [(⟨27, by omega⟩, 6), (⟨28, by omega⟩, 1)] | 11 => [(⟨4, by omega⟩, 3), (⟨28, by omega⟩, 6), (⟨36, by omega⟩, 2)] | _ => []
    | _ => []

def seedJacZRows (i : Fin 44) : List (Fin 45 × ℤ) :=
  match i.val / 16 with
    | 0 => match i.val % 16 with | 0 => [(⟨0, by omega⟩, (3 : ℤ))] | 1 => [(⟨0, by omega⟩, (-6 : ℤ)), (⟨1, by omega⟩, (3 : ℤ)), (⟨5, by omega⟩, (1 : ℤ)), (⟨10, by omega⟩, (1 : ℤ)), (⟨37, by omega⟩, (-2 : ℤ))] | 2 => [(⟨0, by omega⟩, (15 : ℤ)), (⟨1, by omega⟩, (-6 : ℤ)), (⟨2, by omega⟩, (3 : ℤ)), (⟨5, by omega⟩, (-1 : ℤ)), (⟨6, by omega⟩, (1 : ℤ)), (⟨11, by omega⟩, (1 : ℤ)), (⟨38, by omega⟩, (-2 : ℤ))] | 3 => [(⟨0, by omega⟩, (-12 : ℤ)), (⟨1, by omega⟩, (15 : ℤ)), (⟨2, by omega⟩, (-6 : ℤ)), (⟨5, by omega⟩, (-1 : ℤ)), (⟨6, by omega⟩, (-1 : ℤ)), (⟨7, by omega⟩, (1 : ℤ)), (⟨12, by omega⟩, (1 : ℤ)), (⟨39, by omega⟩, (-2 : ℤ))] | 4 => [(⟨0, by omega⟩, (12 : ℤ)), (⟨1, by omega⟩, (-12 : ℤ)), (⟨2, by omega⟩, (15 : ℤ)), (⟨5, by omega⟩, (1 : ℤ)), (⟨6, by omega⟩, (-1 : ℤ)), (⟨7, by omega⟩, (-1 : ℤ)), (⟨13, by omega⟩, (1 : ℤ)), (⟨40, by omega⟩, (-2 : ℤ))] | 5 => [(⟨1, by omega⟩, (12 : ℤ)), (⟨2, by omega⟩, (-12 : ℤ)), (⟨6, by omega⟩, (1 : ℤ)), (⟨7, by omega⟩, (-1 : ℤ)), (⟨14, by omega⟩, (1 : ℤ))] | 6 => [(⟨2, by omega⟩, (12 : ℤ)), (⟨7, by omega⟩, (1 : ℤ))] | 7 => [(⟨0, by omega⟩, (12 : ℤ)), (⟨3, by omega⟩, (3 : ℤ)), (⟨29, by omega⟩, (2 : ℤ)), (⟨37, by omega⟩, (-2 : ℤ))] | 8 => [(⟨0, by omega⟩, (-12 : ℤ)), (⟨1, by omega⟩, (12 : ℤ)), (⟨3, by omega⟩, (-6 : ℤ)), (⟨5, by omega⟩, (1 : ℤ)), (⟨8, by omega⟩, (1 : ℤ)), (⟨15, by omega⟩, (1 : ℤ)), (⟨29, by omega⟩, (2 : ℤ)), (⟨30, by omega⟩, (2 : ℤ)), (⟨37, by omega⟩, (-2 : ℤ)), (⟨38, by omega⟩, (-2 : ℤ)), (⟨41, by omega⟩, (-2 : ℤ))] | 9 => [(⟨0, by omega⟩, (24 : ℤ)), (⟨1, by omega⟩, (-12 : ℤ)), (⟨2, by omega⟩, (12 : ℤ)), (⟨3, by omega⟩, (15 : ℤ)), (⟨5, by omega⟩, (-1 : ℤ)), (⟨6, by omega⟩, (1 : ℤ)), (⟨8, by omega⟩, (-1 : ℤ)), (⟨16, by omega⟩, (1 : ℤ)), (⟨30, by omega⟩, (2 : ℤ)), (⟨31, by omega⟩, (2 : ℤ)), (⟨38, by omega⟩, (-2 : ℤ)), (⟨39, by omega⟩, (-2 : ℤ)), (⟨42, by omega⟩, (-2 : ℤ))] | 10 => [(⟨1, by omega⟩, (24 : ℤ)), (⟨2, by omega⟩, (-12 : ℤ)), (⟨3, by omega⟩, (-12 : ℤ)), (⟨6, by omega⟩, (-1 : ℤ)), (⟨7, by omega⟩, (1 : ℤ)), (⟨8, by omega⟩, (-1 : ℤ)), (⟨17, by omega⟩, (1 : ℤ)), (⟨31, by omega⟩, (2 : ℤ)), (⟨39, by omega⟩, (-2 : ℤ)), (⟨40, by omega⟩, (-2 : ℤ))] | 11 => [(⟨2, by omega⟩, (24 : ℤ)), (⟨3, by omega⟩, (12 : ℤ)), (⟨7, by omega⟩, (-1 : ℤ)), (⟨8, by omega⟩, (1 : ℤ)), (⟨40, by omega⟩, (-2 : ℤ))] | 12 => [(⟨0, by omega⟩, (12 : ℤ)), (⟨3, by omega⟩, (12 : ℤ)), (⟨5, by omega⟩, (1 : ℤ)), (⟨29, by omega⟩, (-2 : ℤ)), (⟨32, by omega⟩, (2 : ℤ)), (⟨41, by omega⟩, (-2 : ℤ))] | 13 => [(⟨1, by omega⟩, (12 : ℤ)), (⟨3, by omega⟩, (-12 : ℤ)), (⟨6, by omega⟩, (1 : ℤ)), (⟨8, by omega⟩, (1 : ℤ)), (⟨18, by omega⟩, (1 : ℤ)), (⟨30, by omega⟩, (-2 : ℤ)), (⟨32, by omega⟩, (2 : ℤ)), (⟨41, by omega⟩, (-2 : ℤ)), (⟨42, by omega⟩, (-2 : ℤ))] | 14 => [(⟨2, by omega⟩, (12 : ℤ)), (⟨3, by omega⟩, (24 : ℤ)), (⟨7, by omega⟩, (1 : ℤ)), (⟨8, by omega⟩, (-1 : ℤ)), (⟨31, by omega⟩, (-2 : ℤ)), (⟨42, by omega⟩, (-2 : ℤ))] | 15 => [(⟨3, by omega⟩, (12 : ℤ)), (⟨8, by omega⟩, (1 : ℤ)), (⟨32, by omega⟩, (-2 : ℤ))] | _ => []
    | 1 => match i.val % 16 with | 0 => [(⟨5, by omega⟩, (-1 : ℤ)), (⟨10, by omega⟩, (1 : ℤ)), (⟨33, by omega⟩, (2 : ℤ))] | 1 => [(⟨6, by omega⟩, (-1 : ℤ)), (⟨11, by omega⟩, (1 : ℤ)), (⟨19, by omega⟩, (1 : ℤ)), (⟨29, by omega⟩, (-2 : ℤ)), (⟨33, by omega⟩, (2 : ℤ)), (⟨34, by omega⟩, (2 : ℤ))] | 2 => [(⟨5, by omega⟩, (1 : ℤ)), (⟨7, by omega⟩, (-1 : ℤ)), (⟨12, by omega⟩, (1 : ℤ)), (⟨20, by omega⟩, (1 : ℤ)), (⟨29, by omega⟩, (2 : ℤ)), (⟨30, by omega⟩, (-2 : ℤ)), (⟨34, by omega⟩, (2 : ℤ)), (⟨35, by omega⟩, (2 : ℤ))] | 3 => [(⟨6, by omega⟩, (1 : ℤ)), (⟨13, by omega⟩, (1 : ℤ)), (⟨21, by omega⟩, (1 : ℤ)), (⟨30, by omega⟩, (2 : ℤ)), (⟨31, by omega⟩, (-2 : ℤ)), (⟨35, by omega⟩, (2 : ℤ))] | 4 => [(⟨7, by omega⟩, (1 : ℤ)), (⟨14, by omega⟩, (1 : ℤ)), (⟨31, by omega⟩, (2 : ℤ))] | 5 => [(⟨5, by omega⟩, (-1 : ℤ)), (⟨8, by omega⟩, (-1 : ℤ)), (⟨15, by omega⟩, (1 : ℤ)), (⟨33, by omega⟩, (-2 : ℤ))] | 6 => [(⟨6, by omega⟩, (-1 : ℤ)), (⟨16, by omega⟩, (1 : ℤ)), (⟨22, by omega⟩, (1 : ℤ)), (⟨32, by omega⟩, (-2 : ℤ)), (⟨34, by omega⟩, (-2 : ℤ))] | 7 => [(⟨7, by omega⟩, (-1 : ℤ)), (⟨8, by omega⟩, (1 : ℤ)), (⟨17, by omega⟩, (1 : ℤ)), (⟨32, by omega⟩, (2 : ℤ)), (⟨35, by omega⟩, (-2 : ℤ))] | 8 => [(⟨8, by omega⟩, (-1 : ℤ)), (⟨18, by omega⟩, (1 : ℤ))] | 9 => [(⟨0, by omega⟩, (6 : ℤ)), (⟨4, by omega⟩, (3 : ℤ)), (⟨10, by omega⟩, (-1 : ℤ)), (⟨37, by omega⟩, (-2 : ℤ))] | 10 => [(⟨0, by omega⟩, (-6 : ℤ)), (⟨1, by omega⟩, (6 : ℤ)), (⟨4, by omega⟩, (-6 : ℤ)), (⟨5, by omega⟩, (1 : ℤ)), (⟨9, by omega⟩, (1 : ℤ)), (⟨11, by omega⟩, (-1 : ℤ)), (⟨23, by omega⟩, (1 : ℤ)), (⟨33, by omega⟩, (-2 : ℤ)), (⟨37, by omega⟩, (-2 : ℤ)), (⟨38, by omega⟩, (-2 : ℤ)), (⟨43, by omega⟩, (-2 : ℤ))] | 11 => [(⟨0, by omega⟩, (12 : ℤ)), (⟨1, by omega⟩, (-6 : ℤ)), (⟨2, by omega⟩, (6 : ℤ)), (⟨4, by omega⟩, (15 : ℤ)), (⟨6, by omega⟩, (1 : ℤ)), (⟨9, by omega⟩, (-1 : ℤ)), (⟨12, by omega⟩, (-1 : ℤ)), (⟨24, by omega⟩, (1 : ℤ)), (⟨33, by omega⟩, (2 : ℤ)), (⟨34, by omega⟩, (-2 : ℤ)), (⟨38, by omega⟩, (-2 : ℤ)), (⟨39, by omega⟩, (-2 : ℤ)), (⟨44, by omega⟩, (-2 : ℤ))] | 12 => [(⟨1, by omega⟩, (12 : ℤ)), (⟨2, by omega⟩, (-6 : ℤ)), (⟨4, by omega⟩, (-12 : ℤ)), (⟨7, by omega⟩, (1 : ℤ)), (⟨9, by omega⟩, (-1 : ℤ)), (⟨13, by omega⟩, (-1 : ℤ)), (⟨25, by omega⟩, (1 : ℤ)), (⟨34, by omega⟩, (2 : ℤ)), (⟨35, by omega⟩, (-2 : ℤ)), (⟨39, by omega⟩, (-2 : ℤ)), (⟨40, by omega⟩, (-2 : ℤ))] | 13 => [(⟨2, by omega⟩, (12 : ℤ)), (⟨4, by omega⟩, (12 : ℤ)), (⟨9, by omega⟩, (1 : ℤ)), (⟨14, by omega⟩, (-1 : ℤ)), (⟨35, by omega⟩, (2 : ℤ)), (⟨40, by omega⟩, (-2 : ℤ))] | 14 => [(⟨0, by omega⟩, (12 : ℤ)), (⟨3, by omega⟩, (6 : ℤ)), (⟨4, by omega⟩, (12 : ℤ)), (⟨5, by omega⟩, (-1 : ℤ)), (⟨15, by omega⟩, (-1 : ℤ)), (⟨19, by omega⟩, (1 : ℤ)), (⟨41, by omega⟩, (-2 : ℤ)), (⟨43, by omega⟩, (-2 : ℤ))] | 15 => [(⟨1, by omega⟩, (12 : ℤ)), (⟨3, by omega⟩, (-6 : ℤ)), (⟨4, by omega⟩, (-12 : ℤ)), (⟨6, by omega⟩, (-1 : ℤ)), (⟨8, by omega⟩, (1 : ℤ)), (⟨9, by omega⟩, (1 : ℤ)), (⟨16, by omega⟩, (-1 : ℤ)), (⟨20, by omega⟩, (1 : ℤ)), (⟨26, by omega⟩, (1 : ℤ)), (⟨41, by omega⟩, (-2 : ℤ)), (⟨42, by omega⟩, (-2 : ℤ)), (⟨43, by omega⟩, (-2 : ℤ)), (⟨44, by omega⟩, (-2 : ℤ))] | _ => []
    | 2 => match i.val % 16 with | 0 => [(⟨2, by omega⟩, (12 : ℤ)), (⟨3, by omega⟩, (12 : ℤ)), (⟨4, by omega⟩, (24 : ℤ)), (⟨7, by omega⟩, (-1 : ℤ)), (⟨9, by omega⟩, (-1 : ℤ)), (⟨17, by omega⟩, (-1 : ℤ)), (⟨21, by omega⟩, (1 : ℤ)), (⟨42, by omega⟩, (-2 : ℤ)), (⟨44, by omega⟩, (-2 : ℤ))] | 1 => [(⟨3, by omega⟩, (12 : ℤ)), (⟨4, by omega⟩, (12 : ℤ)), (⟨8, by omega⟩, (-1 : ℤ)), (⟨9, by omega⟩, (1 : ℤ)), (⟨18, by omega⟩, (-1 : ℤ)), (⟨22, by omega⟩, (1 : ℤ))] | 2 => [(⟨9, by omega⟩, (-1 : ℤ)), (⟨19, by omega⟩, (-1 : ℤ)), (⟨23, by omega⟩, (1 : ℤ)), (⟨29, by omega⟩, (2 : ℤ)), (⟨36, by omega⟩, (2 : ℤ))] | 3 => [(⟨20, by omega⟩, (-1 : ℤ)), (⟨24, by omega⟩, (1 : ℤ)), (⟨27, by omega⟩, (1 : ℤ)), (⟨30, by omega⟩, (2 : ℤ)), (⟨36, by omega⟩, (2 : ℤ))] | 4 => [(⟨9, by omega⟩, (1 : ℤ)), (⟨21, by omega⟩, (-1 : ℤ)), (⟨25, by omega⟩, (1 : ℤ)), (⟨31, by omega⟩, (2 : ℤ))] | 5 => [(⟨9, by omega⟩, (-1 : ℤ)), (⟨22, by omega⟩, (-1 : ℤ)), (⟨26, by omega⟩, (1 : ℤ)), (⟨32, by omega⟩, (2 : ℤ)), (⟨36, by omega⟩, (-2 : ℤ))] | 6 => [(⟨0, by omega⟩, (3 : ℤ)), (⟨4, by omega⟩, (6 : ℤ)), (⟨23, by omega⟩, (-1 : ℤ)), (⟨33, by omega⟩, (2 : ℤ)), (⟨43, by omega⟩, (-2 : ℤ))] | 7 => [(⟨1, by omega⟩, (3 : ℤ)), (⟨4, by omega⟩, (-6 : ℤ)), (⟨9, by omega⟩, (1 : ℤ)), (⟨24, by omega⟩, (-1 : ℤ)), (⟨28, by omega⟩, (1 : ℤ)), (⟨34, by omega⟩, (2 : ℤ)), (⟨36, by omega⟩, (-2 : ℤ)), (⟨43, by omega⟩, (-2 : ℤ)), (⟨44, by omega⟩, (-2 : ℤ))] | 8 => [(⟨2, by omega⟩, (3 : ℤ)), (⟨4, by omega⟩, (12 : ℤ)), (⟨25, by omega⟩, (-1 : ℤ)), (⟨35, by omega⟩, (2 : ℤ)), (⟨36, by omega⟩, (2 : ℤ)), (⟨44, by omega⟩, (-2 : ℤ))] | 9 => [(⟨3, by omega⟩, (3 : ℤ)), (⟨4, by omega⟩, (12 : ℤ)), (⟨9, by omega⟩, (-1 : ℤ)), (⟨26, by omega⟩, (-1 : ℤ)), (⟨27, by omega⟩, (1 : ℤ))] | 10 => [(⟨27, by omega⟩, (-1 : ℤ)), (⟨28, by omega⟩, (1 : ℤ))] | 11 => [(⟨4, by omega⟩, (3 : ℤ)), (⟨28, by omega⟩, (-1 : ℤ)), (⟨36, by omega⟩, (2 : ℤ))] | _ => []
    | _ => []

def spShiftCoeff (e m : Tuple) (t : SpTree) : ℕ :=
  if m 0 ≤ e 0 ∧ m 1 ≤ e 1 ∧ m 2 ≤ e 2 ∧ m 3 ≤ e 3 then
    spTreeCoeff (fun i => e i - m i) t
  else 0

def spZShiftCoeff (e m : Tuple) (p : SparsePolyZ) : ℤ :=
  if m 0 ≤ e 0 ∧ m 1 ≤ e 1 ∧ m 2 ≤ e 2 ∧ m 3 ≤ e 3 then
    spZCoeff (fun i => e i - m i) p
  else 0

def jacEntryNat (e : Fin 44) (j : Fin 45) : ℕ :=
  if h0 : j.val < 5 then
    spShiftCoeff (E44 e) (Q1Mons ⟨j.val, h0⟩) sp_3Q1sq
  else if h1 : j.val < 10 then
    spShiftCoeff (E44 e) (Q2Mons ⟨j.val - 5, by omega⟩) sp_g2
  else if h2 : j.val < 29 then
    spShiftCoeff (E44 e) (g2Mons ⟨j.val - 10, by omega⟩) sp_Q2
  else if h3 : j.val < 37 then
    spShiftCoeff (E44 e) (AMons ⟨j.val - 29, by omega⟩) sp_2A
  else
    spShiftCoeff (E44 e) (BMons ⟨j.val - 37, by omega⟩) sp_m2B

def jacEntryZ (e : Fin 44) (j : Fin 45) : ℤ :=
  if h0 : j.val < 5 then
    spZShiftCoeff (E44 e) (Q1Mons ⟨j.val, h0⟩) spZ_3Q1sq
  else if h1 : j.val < 10 then
    spZShiftCoeff (E44 e) (Q2Mons ⟨j.val - 5, by omega⟩) spZ_g2
  else if h2 : j.val < 29 then
    spZShiftCoeff (E44 e) (g2Mons ⟨j.val - 10, by omega⟩) spZ_Q2
  else if h3 : j.val < 37 then
    spZShiftCoeff (E44 e) (AMons ⟨j.val - 29, by omega⟩) spZ_2A
  else
    spZShiftCoeff (E44 e) (BMons ⟨j.val - 37, by omega⟩) spZ_m2B

def rowLookup {α R : Type*} [DecidableEq α] [Zero R] : List (α × R) → α → R
  | [], _ => 0
  | (k, v) :: rest, x => if k = x then v else rowLookup rest x

def rowDot {α R : Type*} [AddCommMonoid R] [Mul R] (f : α → R) : List (α × R) → R
  | [] => 0
  | (k, v) :: rest => v * f k + rowDot f rest

private theorem rowDot_eq_sum {n : ℕ} {R : Type*} [CommRing R] (row : List (Fin n × R))
    (hnd : (row.map Prod.fst).Nodup) (f : Fin n → R) :
    rowDot f row = ∑ j : Fin n, rowLookup row j * f j := by
  induction row with
  | nil => simp [rowDot, rowLookup]
  | cons kv rest ih =>
      rcases kv with ⟨k, v⟩
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
      have hnot : ∀ x, (k, x) ∉ rest := fun x hx => hnd.1 ⟨(k, x), hx, rfl⟩
      have hlook_k : rowLookup rest k = 0 := by
        clear ih hnd
        induction rest with
        | nil => rfl
        | cons ab tl ih2 =>
            rcases ab with ⟨a, b⟩
            have hak : a ≠ k := fun h => hnot b (h ▸ List.mem_cons_self)
            simp [rowLookup, hak, ih2 (fun x hx => hnot x (List.mem_cons_of_mem _ hx))]
      simp only [rowDot, ih hnd.2]
      have hrest : ∑ j : Fin n, rowLookup rest j * f j =
          ∑ j ∈ Finset.univ.erase k, rowLookup rest j * f j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), hlook_k, zero_mul, zero_add]
      rw [hrest]
      conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      congr 1
      · simp [rowLookup]
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hkj : k ≠ j := (Finset.ne_of_mem_erase hj).symm
        simp [rowLookup, hkj]

private theorem rowDotNat_cast_eq_sum {n : ℕ} (row : List (Fin n × ℕ))
    (hnd : (row.map Prod.fst).Nodup) (f : Fin n → ℕ) :
    ((rowDot f row : ℕ) : ZMod 7) = ∑ j : Fin n, ((rowLookup row j : ℕ) : ZMod 7) * (f j : ZMod 7) := by
  let row7 : List (Fin n × ZMod 7) := row.map (fun kv => (kv.1, (kv.2 : ZMod 7)))
  have hnd7 : (row7.map Prod.fst).Nodup := by
    have : row7.map Prod.fst = row.map Prod.fst := by simp [row7, Function.comp_def]
    rw [this]; exact hnd
  have hdot : ∀ (l : List (Fin n × ℕ)),
      ((rowDot f l : ℕ) : ZMod 7) =
        rowDot (fun j => (f j : ZMod 7)) (l.map (fun kv => (kv.1, (kv.2 : ZMod 7)))) := by
    intro l
    induction l with
    | nil => simp [rowDot]
    | cons kv rest ih =>
        simp only [List.map_cons, rowDot, Nat.cast_add, Nat.cast_mul]
        exact congrArg (_ + ·) ih
  have hlook : ∀ (l : List (Fin n × ℕ)) (j : Fin n),
      rowLookup (l.map (fun kv => (kv.1, (kv.2 : ZMod 7)))) j = ((rowLookup l j : ℕ) : ZMod 7) := by
    intro l j
    induction l with
    | nil => simp [rowLookup]
    | cons kv rest ih =>
        rcases kv with ⟨k, v⟩
        simp only [List.map_cons, rowLookup]
        split_ifs
        · rfl
        · exact ih
  rw [hdot row, rowDot_eq_sum row7 hnd7 (fun j => (f j : ZMod 7))]
  refine Finset.sum_congr rfl fun j _ => by rw [hlook row j]

private theorem psiJac_seedZ_eq_jacEntryZ (e : Fin 44) (j : Fin 45) :
    psiJac seedZ e j = jacEntryZ e j := by
  by_cases h0 : j.val < 5
  · simp only [psiJac, psiJacCol, jacEntryZ, spZShiftCoeff, h0, ↓reduceDIte]
    rw [show (3 : ℤ) • (polyQ1 seedZ) ^ 2 = (3 : ℤ) • seedQ1 ^ 2 from rfl,
      eq_evalMvZ_3Q1sq, coeff_mul_monomial_toExp]
    split_ifs <;> simp only [coeff_evalMvZ, Int.cast_id]
  · by_cases h1 : j.val < 10
    · simp only [psiJac, psiJacCol, jacEntryZ, spZShiftCoeff, h0, h1, ↓reduceDIte]
      rw [show polyG2 seedZ = seedG2 from rfl, eq_evalMvZ_g2, coeff_mul_monomial_toExp]
      split_ifs <;> simp only [coeff_evalMvZ, Int.cast_id]
    · by_cases h2 : j.val < 29
      · simp only [psiJac, psiJacCol, jacEntryZ, spZShiftCoeff, h0, h1, h2, ↓reduceDIte]
        rw [show polyQ2 seedZ = seedQ2 from rfl, eq_evalMvZ_Q2, coeff_mul_monomial_toExp]
        split_ifs <;> simp only [coeff_evalMvZ, Int.cast_id]
      · by_cases h3 : j.val < 37
        · simp only [psiJac, psiJacCol, jacEntryZ, spZShiftCoeff, h0, h1, h2, h3, ↓reduceDIte]
          rw [show (2 : ℤ) • polyA seedZ = (2 : ℤ) • seedA from rfl, eq_evalMvZ_2A, coeff_mul_monomial_toExp]
          split_ifs <;> simp only [coeff_evalMvZ, Int.cast_id]
        · simp only [psiJac, psiJacCol, jacEntryZ, spZShiftCoeff, h0, h1, h2, h3, ↓reduceDIte]
          rw [show (-2 : ℤ) • polyB seedZ = (-2 : ℤ) • seedB from rfl, eq_evalMvZ_m2B, coeff_mul_monomial_toExp]
          split_ifs <;> simp only [coeff_evalMvZ, Int.cast_id]

private theorem psiJac_seedZ_mod7_eq (e : Fin 44) (j : Fin 45) :
    ((psiJac seedZ).map (Int.castRingHom (ZMod 7))) e j = (jacEntryNat e j : ZMod 7) := by
  by_cases h0 : j.val < 5
  · simp only [Matrix.map_apply, psiJac, ← MvPolynomial.coeff_map, psiJacCol, jacEntryNat, spShiftCoeff,
      h0, ↓reduceDIte]
    rw [map_mul, show (3 : ℤ) • (polyQ1 seedZ) ^ 2 = (3 : ℤ) • seedQ1 ^ 2 from rfl,
      map7_3Q1sq, map_monomial, map_one, coeff_mul_monomial_toExp]
    split_ifs <;> simp only [coeff_evalMvTree, Nat.cast_zero]
  · by_cases h1 : j.val < 10
    · simp only [Matrix.map_apply, psiJac, ← MvPolynomial.coeff_map, psiJacCol, jacEntryNat, spShiftCoeff,
        h0, h1, ↓reduceDIte]
      rw [map_mul, show polyG2 seedZ = seedG2 from rfl, map7_g2, map_monomial, map_one, coeff_mul_monomial_toExp]
      split_ifs <;> simp only [coeff_evalMvTree, Nat.cast_zero]
    · by_cases h2 : j.val < 29
      · simp only [Matrix.map_apply, psiJac, ← MvPolynomial.coeff_map, psiJacCol, jacEntryNat, spShiftCoeff,
          h0, h1, h2, ↓reduceDIte]
        rw [map_mul, show polyQ2 seedZ = seedQ2 from rfl, map7_Q2, map_monomial, map_one, coeff_mul_monomial_toExp]
        split_ifs <;> simp only [coeff_evalMvTree, Nat.cast_zero]
      · by_cases h3 : j.val < 37
        · simp only [Matrix.map_apply, psiJac, ← MvPolynomial.coeff_map, psiJacCol, jacEntryNat, spShiftCoeff,
            h0, h1, h2, h3, ↓reduceDIte]
          rw [map_mul, show (2 : ℤ) • polyA seedZ = (2 : ℤ) • seedA from rfl,
            map7_2A, map_monomial, map_one, coeff_mul_monomial_toExp]
          split_ifs <;> simp only [coeff_evalMvTree, Nat.cast_zero]
        · simp only [Matrix.map_apply, psiJac, ← MvPolynomial.coeff_map, psiJacCol, jacEntryNat, spShiftCoeff,
            h0, h1, h2, h3, ↓reduceDIte]
          rw [map_mul, show (-2 : ℤ) • polyB seedZ = (-2 : ℤ) • seedB from rfl,
            map7_m2B, map_monomial, map_one, coeff_mul_monomial_toExp]
          split_ifs <;> simp only [coeff_evalMvTree, Nat.cast_zero]

private theorem jacPivNat_lookup :
    ∀ e j : Fin 44, jacEntryNat e (pivCols j) % 7 = rowLookup (seedJacPivRowsNat e) j := by decide

private theorem jacPivNat_nodup :
    ∀ e : Fin 44, ((seedJacPivRowsNat e).map Prod.fst).Nodup := by decide

private theorem jacPivNat_mul_inv :
    ∀ e k : Fin 44, rowDot (fun j => seedJacInvNat j k) (seedJacPivRowsNat e) % 7 =
      if e = k then 1 else 0 := by decide

private theorem nat_cast_zmod7_eq_mod (n : ℕ) : (n : ZMod 7) = ((n % 7 : ℕ) : ZMod 7) := by
  have h1 : n = 7 * (n / 7) + n % 7 := (Nat.div_add_mod n 7).symm
  have h7 : ((7 : ℕ) : ZMod 7) = 0 := by decide
  calc
    (n : ZMod 7) = ((7 * (n / 7) + n % 7 : ℕ) : ZMod 7) := by rw [← h1]
    _ = ((7 : ℕ) : ZMod 7) * ((n / 7 : ℕ) : ZMod 7) + ((n % 7 : ℕ) : ZMod 7) := by push_cast; rfl
    _ = ((n % 7 : ℕ) : ZMod 7) := by rw [h7, zero_mul, zero_add]

theorem seed_jac_sub_det_ne_zero :
    ((psiJac seedZ).submatrix id pivCols).det ≠ 0 := by
  have hmul : (((psiJac seedZ).submatrix id pivCols).map (Int.castRingHom (ZMod 7))) *
      seedJacInvMod7 = 1 := by
    ext e k
    simp only [Matrix.mul_apply, Matrix.one_apply, Matrix.map_apply, Matrix.submatrix_apply, id_eq,
      seedJacInvMod7]
    have hrow : ∀ j : Fin 44, (Int.castRingHom (ZMod 7)) (psiJac seedZ e (pivCols j)) =
        ((rowLookup (R := ℕ) (seedJacPivRowsNat e) j : ℕ) : ZMod 7) := by
      intro j
      rw [show (Int.castRingHom (ZMod 7)) (psiJac seedZ e (pivCols j)) =
        ((psiJac seedZ).map (Int.castRingHom (ZMod 7))) e (pivCols j) from rfl,
        psiJac_seedZ_mod7_eq, nat_cast_zmod7_eq_mod, jacPivNat_lookup]
    simp only [hrow]
    rw [← rowDotNat_cast_eq_sum (seedJacPivRowsNat e) (jacPivNat_nodup e) (fun j => seedJacInvNat j k),
      nat_cast_zmod7_eq_mod, jacPivNat_mul_inv e k]
    split_ifs <;> simp
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_one] at hdet
  change ((Int.castRingHom (ZMod 7)).mapMatrix ((psiJac seedZ).submatrix id pivCols)).det *
    seedJacInvMod7.det = 1 at hdet
  rw [← RingHom.map_det] at hdet
  intro h0
  rw [h0, map_zero, zero_mul] at hdet
  exact (by decide : (0 : ZMod 7) ≠ 1) hdet

theorem seed_jac_sub_det_ne_zero_field (K : Type*) [Field K] [CharZero K] :
    ((psiJac (fun j => (seedZ j : K))).submatrix id pivCols).det ≠ 0 := by
  have hmap : (psiJac (fun j => (seedZ j : K))).submatrix id pivCols =
      (Int.castRingHom K).mapMatrix ((psiJac seedZ).submatrix id pivCols) := by
    ext e j
    simp only [Matrix.submatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply, id_eq]
    exact (congrFun (congrFun (map_psiJac (Int.castRingHom K) seedZ) e) (pivCols j)).symm
  rw [hmap, ← RingHom.map_det]
  exact Int.cast_ne_zero.mpr seed_jac_sub_det_ne_zero

private theorem jacZ_lookup :
    ∀ e : Fin 44, ∀ j : Fin 45, jacEntryZ e j = rowLookup (seedJacZRows e) j := by decide +kernel

private theorem jacZ_nodup :
    ∀ e : Fin 44, ((seedJacZRows e).map Prod.fst).Nodup := by decide

private theorem jacZ_mul_tangentZ :
    ∀ e : Fin 44, rowDot seedTangentZ (seedJacZRows e) = 0 := by decide

theorem seed_jac_mulVec_tangentZ :
    (psiJac seedZ).mulVec seedTangentZ = 0 := by
  ext e
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
  have hrow : ∀ j : Fin 45, psiJac seedZ e j = rowLookup (seedJacZRows e) j :=
    fun j => (psiJac_seedZ_eq_jacEntryZ e j).trans (jacZ_lookup e j)
  simp only [hrow]
  rw [← rowDot_eq_sum (seedJacZRows e) (jacZ_nodup e)]
  exact jacZ_mul_tangentZ e

def ellOfQuad (a0 a1 a2 a3 : ℕ) : ℤ :=
  if a0 + a1 + a2 + a3 ≠ 9 then 0 else
  match a0 with
  | 0 => match a1 with
    | 0 => match a2 with | 0 => (593139040081459686692991404266255396 : ℤ) | 1 => (-144089132683481517602302800541992976 : ℤ) | 2 => (43321607847576521441473031978102556 : ℤ) | 3 => (12425988001993679902552932714074608 : ℤ) | 4 => (2515665554176991313324128463026761 : ℤ) | 5 => (4541741430243078669089594379008480 : ℤ) | 6 => (-13691629327220726467856861465276068 : ℤ) | 7 => (-46851725871695883614610344214240688 : ℤ) | 8 => (-61486121883395900179662657453144030 : ℤ) | 9 => (-3362326793936124384265910607989869 : ℤ) | _ => 0
    | 1 => match a2 with | 0 => (378853752397054202901536428763556617 : ℤ) | 1 => (-21330975004766893511472515213529233 : ℤ) | 2 => (896781637801597934071841057717971 : ℤ) | 3 => (2221912811699175054304875003688006 : ℤ) | 4 => (-12866700948303232883655799491133776 : ℤ) | 5 => (-12689695641016366526150975139562126 : ℤ) | 6 => (-10045789674937963333629797124248735 : ℤ) | 7 => (24216559061356901979714449666371929 : ℤ) | 8 => (85223474722965971118868766699518390 : ℤ) | _ => 0
    | 2 => match a2 with | 0 => (-8879650959048776761814429089047838 : ℤ) | 1 => (-5487177378218599296761756875059505 : ℤ) | 2 => (-27952092884273891137400720950291909 : ℤ) | 3 => (17244805188779233277478952873293932 : ℤ) | 4 => (-5254790298900767773425123796194835 : ℤ) | 5 => (20093683904635827934202528757873143 : ℤ) | 6 => (23751280772965681197576584066904318 : ℤ) | 7 => (54768454236664955010510645063375726 : ℤ) | _ => 0
    | 3 => match a2 with | 0 => (1073722315658603750332627275843644 : ℤ) | 1 => (25554747311647251464690397869391893 : ℤ) | 2 => (-11047112820141175231571937659906891 : ℤ) | 3 => (73972484699338009055519680654659 : ℤ) | 4 => (11166170056848116440605034032355060 : ℤ) | 5 => (2760254875158359985850262796074697 : ℤ) | 6 => (-30545800037790721839388183582839731 : ℤ) | _ => 0
    | 4 => match a2 with | 0 => (11337371001059540062187270988980476 : ℤ) | 1 => (3978367669768602567210062494335264 : ℤ) | 2 => (14415227157439659227295019314034222 : ℤ) | 3 => (-19595243279418873673049485062769116 : ℤ) | 4 => (8822064148678586820759663688884467 : ℤ) | 5 => (-45250333502662144447481101278593975 : ℤ) | _ => 0
    | 5 => match a2 with | 0 => (-38517074954998101580242077013957902 : ℤ) | 1 => (404182463564684781957601250480173 : ℤ) | 2 => (17640962139777538395713272881587381 : ℤ) | 3 => (-5854002896618878842139980408347903 : ℤ) | 4 => (-6958846139722832549716677862223979 : ℤ) | _ => 0
    | 6 => match a2 with | 0 => (-20745457892250570850864090505884310 : ℤ) | 1 => (-1650106713742141176008785257536595 : ℤ) | 2 => (-23200898219928489644003260041701811 : ℤ) | 3 => (26118662601665112757636876714213307 : ℤ) | _ => 0
    | 7 => match a2 with | 0 => (-4139615197023175604012652985307571 : ℤ) | 1 => (3748587992235965993393843140796921 : ℤ) | 2 => (5893882343904483614234518620977739 : ℤ) | _ => 0
    | 8 => match a2 with | 0 => (27495720835567582607205454609727642 : ℤ) | 1 => (7909870936343468826685012399396082 : ℤ) | _ => 0
    | 9 => match a2 with | 0 => (273678983219537485050441579898507 : ℤ) | _ => 0
    | _ => 0
  | 1 => match a1 with
    | 0 => match a2 with | 0 => (-227432300448718455765196416734910424 : ℤ) | 1 => (5380434166494097486080326063522866 : ℤ) | 2 => (25915320124731487754488061653190458 : ℤ) | 3 => (12996862299119150446761306989776466 : ℤ) | 4 => (13739483467543975437930896201659515 : ℤ) | 5 => (1372538250479306193476885668806674 : ℤ) | 6 => (15516036335996207559778456621658084 : ℤ) | 7 => (39211288113036825036239329815685771 : ℤ) | 8 => (36568993079832373378810669983322489 : ℤ) | _ => 0
    | 1 => match a2 with | 0 => (-132371160167417211722670633085183743 : ℤ) | 1 => (-39215779983063506786687862239678651 : ℤ) | 2 => (-36705576217729994451147771994166552 : ℤ) | 3 => (-5507686122524956512521531117805988 : ℤ) | 4 => (6320471969174445441064020910703703 : ℤ) | 5 => (25846060559980588077599952545961953 : ℤ) | 6 => (11526473292278891504781817466464795 : ℤ) | 7 => (-6443760776904909430639529933702314 : ℤ) | _ => 0
    | 2 => match a2 with | 0 => (69777025810541308448320417681008168 : ℤ) | 1 => (42386719507831067547757039366625615 : ℤ) | 2 => (-4574295071299841007023347628865849 : ℤ) | 3 => (-162949955997693199748812184631283 : ℤ) | 4 => (-8501053716967649732979378530129852 : ℤ) | 5 => (-10652272250709824020815313323962863 : ℤ) | 6 => (-33914995463615886717344126556074462 : ℤ) | _ => 0
    | 3 => match a2 with | 0 => (-29130093639670532253554307001214949 : ℤ) | 1 => (14541881923720266954994083321415859 : ℤ) | 2 => (25690498382624892573008440883541692 : ℤ) | 3 => (-16329569761336438704747931766054237 : ℤ) | 4 => (3015095338670500934269054931904166 : ℤ) | 5 => (-38174985010847328066954762987645540 : ℤ) | _ => 0
    | 4 => match a2 with | 0 => (-47927076136818154852845027502825214 : ℤ) | 1 => (-22859983805587395345025226100503806 : ℤ) | 2 => (3625451129520749138114724391169216 : ℤ) | 3 => (-3104492997732693476173837787198572 : ℤ) | 4 => (17918979960651265448747393132146307 : ℤ) | _ => 0
    | 5 => match a2 with | 0 => (3107508015213430677865943920852848 : ℤ) | 1 => (5080282291253811990267028602540093 : ℤ) | 2 => (-25062766558394410133698616632976467 : ℤ) | 3 => (39150529679142687408344569451698359 : ℤ) | _ => 0
    | 6 => match a2 with | 0 => (21779455503873412271224256073843983 : ℤ) | 1 => (6765252412199682078086613678716010 : ℤ) | 2 => (-4595159055612302408886449630639766 : ℤ) | _ => 0
    | 7 => match a2 with | 0 => (30001150935504053245465196973064539 : ℤ) | 1 => (-24429240664864125343759342876039823 : ℤ) | _ => 0
    | 8 => match a2 with | 0 => (-12965113143755123828413632635121437 : ℤ) | _ => 0
    | _ => 0
  | 2 => match a1 with
    | 0 => match a2 with | 0 => (-276460292850898729324973433627176719 : ℤ) | 1 => (4105827864513014654785169738423905 : ℤ) | 2 => (-24279588215736314548594839280091944 : ℤ) | 3 => (-2992020568347965199197402654779227 : ℤ) | 4 => (10862213399417524110153615289712183 : ℤ) | 5 => (12154431232759861609743091080685885 : ℤ) | 6 => (-35325252579416992109828526747775893 : ℤ) | 7 => (-67929882660300809610302187386846344 : ℤ) | _ => 0
    | 1 => match a2 with | 0 => (48446050805774414936847902467478935 : ℤ) | 1 => (43283501145632665481828880424343586 : ℤ) | 2 => (-2352382259600665952718472625177843 : ℤ) | 3 => (-13029650904300926083404611675765059 : ℤ) | 4 => (-21190749357984016259130353669691978 : ℤ) | 5 => (-20698061925647787354445110448211598 : ℤ) | 6 => (-9698436402258984737629676889702533 : ℤ) | _ => 0
    | 2 => match a2 with | 0 => (-34617271017889131550316063876274454 : ℤ) | 1 => (-13410210960553624182406637628876050 : ℤ) | 2 => (42935303571404125850487393756835624 : ℤ) | 3 => (-21584360060237206478173055562249072 : ℤ) | 4 => (23108779243306328868471583689777309 : ℤ) | 5 => (-14423704237881646869378178920741222 : ℤ) | _ => 0
    | 3 => match a2 with | 0 => (-22372328825170903388154629633433321 : ℤ) | 1 => (-33907096625728570576597163760410697 : ℤ) | 2 => (3699423614220087147170244071823875 : ℤ) | 3 => (8061677059115422964431196245156488 : ℤ) | 4 => (20679234835809625434597655928221004 : ℤ) | _ => 0
    | 4 => match a2 with | 0 => (7085875684982033245076006415188112 : ℤ) | 1 => (19495509448693471217562047916574315 : ℤ) | 2 => (-44658009837813283806748101695745583 : ℤ) | 3 => (47972593827821274229104233140582826 : ℤ) | _ => 0
    | 5 => match a2 with | 0 => (22183637967438097053181857324324156 : ℤ) | 1 => (24406214551977220473799886560303391 : ℤ) | 2 => (-10449161952231181251026430038987669 : ℤ) | _ => 0
    | 6 => match a2 with | 0 => (28351044221761912069456411715527944 : ℤ) | 1 => (-47630138884792614987762602917741634 : ℤ) | _ => 0
    | 7 => match a2 with | 0 => (-9216525151519157835019789494324516 : ℤ) | _ => 0
    | _ => 0
  | 3 => match a1 with
    | 0 => match a2 with | 0 => (53826484972268512422928228531001801 : ℤ) | 1 => (69198821270364153236316942077534044 : ℤ) | 2 => (10644480039518484494042834364598623 : ℤ) | 3 => (709832563243049354526284525894456 : ℤ) | 4 => (-19818211107504710065653468000885304 : ℤ) | 5 => (-5182025589651579794666653826553514 : ℤ) | 6 => (29512851710777840298609652925983238 : ℤ) | _ => 0
    | 1 => match a2 with | 0 => (-73833051000952638337003926115953105 : ℤ) | 1 => (-50115787178283618633554409623042602 : ℤ) | 2 => (37427617448879169337965862639029636 : ℤ) | 3 => (-15263888091062761037109034651545369 : ℤ) | 4 => (48954839803286916946071536235739262 : ℤ) | 5 => (-2897230945602755364596361454276427 : ℤ) | _ => 0
    | 2 => match a2 with | 0 => (20014390682660164159602409733192294 : ℤ) | 1 => (-38481391697028411583620511389276546 : ℤ) | 2 => (3536473658222393947421431887192592 : ℤ) | 3 => (-439376657852226768548182284973364 : ℤ) | 4 => (10026962585099801413782342604258141 : ℤ) | _ => 0
    | 3 => match a2 with | 0 => (21627757608702300200070089736603971 : ℤ) | 1 => (45186007831318363790570488800116007 : ℤ) | 2 => (-60987579599149722511496033461799820 : ℤ) | 3 => (50987689166491775163373288072486992 : ℤ) | _ => 0
    | 4 => match a2 with | 0 => (-676345838149298291843368776179650 : ℤ) | 1 => (28031665681497969611914610951472607 : ℤ) | 2 => (-13553654949963874727200267826186241 : ℤ) | _ => 0
    | 5 => match a2 with | 0 => (33431326513015724059723440318068037 : ℤ) | 1 => (-72692905443187025121461219550718101 : ℤ) | _ => 0
    | 6 => match a2 with | 0 => (-2451272739319475756933175815608506 : ℤ) | _ => 0
    | _ => 0
  | 4 => match a1 with
    | 0 => match a2 with | 0 => (-69727223136439623682218756377529200 : ℤ) | 1 => (-74395375394019933182149248903134546 : ℤ) | 2 => (34435596880531204138768459984250409 : ℤ) | 3 => (-4401674691645236926955419361833186 : ℤ) | 4 => (61109271036046778555814627316425147 : ℤ) | 5 => (-38222483525019747474424888202052320 : ℤ) | _ => 0
    | 1 => match a2 with | 0 => (63297891828292829641431290157535880 : ℤ) | 1 => (-40833773956629077536338984014454389 : ℤ) | 2 => (-9493177246078532135983179788572467 : ℤ) | 3 => (-21630126015836243027678535954665342 : ℤ) | 4 => (-10671099340547985940662767843953457 : ℤ) | _ => 0
    | 2 => match a2 with | 0 => (8217546648148676017663452107727921 : ℤ) | 1 => (88121311402722489641057882556951631 : ℤ) | 2 => (-82571939659386928989669089024048892 : ℤ) | 3 => (74096468409798104031844871762264301 : ℤ) | _ => 0
    | 3 => match a2 with | 0 => (-34583442463877868868440532536590347 : ℤ) | 1 => (31731089295718056759084855023296482 : ℤ) | 2 => (-5491977890848451762769071581029753 : ℤ) | _ => 0
    | 4 => match a2 with | 0 => (52926835961709195277285488234642352 : ℤ) | 1 => (-117350915281000308928209321246463684 : ℤ) | _ => 0
    | 5 => match a2 with | 0 => (21954941812657744716866710744694885 : ℤ) | _ => 0
    | _ => 0
  | 5 => match a1 with
    | 0 => match a2 with | 0 => (132496713098656982877748232235069924 : ℤ) | 1 => (-30189293917110593042296149649855766 : ℤ) | 2 => (-8783344682835482781456895262678011 : ℤ) | 3 => (-41448337123340953093332003955550646 : ℤ) | 4 => (-15853124930199565735329421670506971 : ℤ) | _ => 0
    | 1 => match a2 with | 0 => (-41898240530134942615890957515314681 : ℤ) | 1 => (125548928851601658979023745195981267 : ℤ) | 2 => (-97835827750449690026778123675594261 : ℤ) | 3 => (123051308213085020977916407998003563 : ℤ) | _ => 0
    | 2 => match a2 with | 0 => (-73064834160906280452061043925866893 : ℤ) | 1 => (35267562953940450706506286910489074 : ℤ) | 2 => (-5931354548700678531317253866003117 : ℤ) | _ => 0
    | 3 => match a2 with | 0 => (98112843793027559067855977034758359 : ℤ) | 1 => (-178338494880150031439705354708263504 : ℤ) | _ => 0
    | 4 => match a2 with | 0 => (49986607494155714328781321696167492 : ℤ) | _ => 0
    | _ => 0
  | 6 => match a1 with
    | 0 => match a2 with | 0 => (-116293615924154875798040206418449227 : ℤ) | 1 => (159984525732132863117792205180231676 : ℤ) | 2 => (-102237502442094926953733543037427447 : ℤ) | 3 => (184160579249131799533731035314428710 : ℤ) | _ => 0
    | 1 => match a2 with | 0 => (-113898608117535357988400027940321282 : ℤ) | 1 => (25774385707861918570523107121916607 : ℤ) | 2 => (-27561480564536921558995789820668459 : ℤ) | _ => 0
    | 2 => match a2 with | 0 => (186234155195750048708913859591709990 : ℤ) | 1 => (-260910434539536960429374443732312396 : ℤ) | _ => 0
    | 3 => match a2 with | 0 => (81717696789873771087866176719463974 : ℤ) | _ => 0
    | _ => 0
  | 7 => match a1 with
    | 0 => match a2 with | 0 => (-144087902034645951030696177590177048 : ℤ) | 1 => (16991041025026435789066211859238596 : ℤ) | 2 => (-69009817687877874652327793776219105 : ℤ) | _ => 0
    | 1 => match a2 with | 0 => (311783084047351707687937604787691257 : ℤ) | 1 => (-358746262289986650456152567407906657 : ℤ) | _ => 0
    | 2 => match a2 with | 0 => (116985259743814221794372463629953048 : ℤ) | _ => 0
    | _ => 0
  | 8 => match a1 with
    | 0 => match a2 with | 0 => (471767609779484570805729809967922933 : ℤ) | 1 => (-460983764732081577409886110445334104 : ℤ) | _ => 0
    | 1 => match a2 with | 0 => (142759645451676140364895570751869655 : ℤ) | _ => 0
    | _ => 0
  | 9 => match a1 with
    | 0 => match a2 with | 0 => (159750686476702576153961782611108251 : ℤ) | _ => 0
    | _ => 0
  | _ => 0

def spZ_dhA : SparsePolyZ := [(0,1,0,2,(-79521123 : ℤ)), (0,1,1,1,(392898144 : ℤ)), (0,1,2,0,(-55725711 : ℤ)), (0,3,0,0,(73753134 : ℤ)), (1,0,0,2,(-308750346 : ℤ)), (1,0,1,1,(811322418 : ℤ)),
    (1,0,2,0,(13114269 : ℤ)), (3,0,0,0,(-796805691 : ℤ))]

def spZ_dhB : SparsePolyZ := [(0,0,0,3,(-82992714 : ℤ)), (0,0,1,2,(92903139 : ℤ)), (0,0,2,1,(481619829 : ℤ)), (0,0,3,0,(-67000638 : ℤ)), (0,2,0,1,(-79100922 : ℤ)), (0,2,1,0,(-59686515 : ℤ)),
    (2,0,0,1,(-178876788 : ℤ)), (2,0,1,0,(-355298034 : ℤ))]

def spZ_dh : SparsePolyZ := spZ_dhA ++ spZ_dhB

def spZ_testPrefix : SparsePolyZ := mulTermSpZ (3, 0, 1, 0, (-1 : ℤ)) spZ_Q1

def evalEllShiftList (a0 a1 a2 a3 : ℕ) : SparsePolyZ → ℤ
  | [] => 0
  | (e0, e1, e2, e3, c) :: rest => ellOfQuad (a0 + e0) (a1 + e1) (a2 + e2) (a3 + e3) * c +
      evalEllShiftList a0 a1 a2 a3 rest

def evalEllMulList : SparsePolyZ → SparsePolyZ → ℤ
  | [], _ => 0
  | (a0, a1, a2, a3, ca) :: rest, q =>
      ca * evalEllShiftList a0 a1 a2 a3 q + evalEllMulList rest q

noncomputable section SeedArtinianDualProof

/-- Degree-9 linear functional induced by `ellOfQuad` (exact integer dual of Artinian ideal). -/
def evalEll (K : Type*) [CommRing K] (p : MvPolynomial (Fin 4) K) : K :=
  ∑ e ∈ p.support, (ellOfQuad (e 0) (e 1) (e 2) (e 3) : K) * p.coeff e

private theorem evalEll_eq_sum_of_subset {K : Type*} [CommRing K]
    (p : MvPolynomial (Fin 4) K) {s : Finset Exp} (hs : p.support ⊆ s) :
    evalEll K p = ∑ e ∈ s, (ellOfQuad (e 0) (e 1) (e 2) (e 3) : K) * p.coeff e := by
  unfold evalEll
  refine Finset.sum_subset hs fun e _ he => ?_
  rw [MvPolynomial.notMem_support_iff.mp he, mul_zero]

theorem evalEll_zero (K : Type*) [CommRing K] : evalEll K 0 = 0 := by
  simp [evalEll]

theorem evalEll_monomial {K : Type*} [CommRing K] (e : Exp) (c : K) :
    evalEll K (monomial e c) = (ellOfQuad (e 0) (e 1) (e 2) (e 3) : K) * c := by
  classical
  rw [evalEll_eq_sum_of_subset (monomial e c) (s := {e}) (by
    intro m hm
    rw [Finset.mem_singleton]
    have hne := MvPolynomial.mem_support_iff.mp hm
    rw [MvPolynomial.coeff_monomial] at hne
    by_contra h
    exact hne (by simp [Ne.symm h]))]
  simp [MvPolynomial.coeff_monomial]

theorem evalEll_add {K : Type*} [CommRing K] (p q : MvPolynomial (Fin 4) K) :
    evalEll K (p + q) = evalEll K p + evalEll K q := by
  classical
  have hsub : (p + q).support ⊆ p.support ∪ q.support := MvPolynomial.support_add
  rw [evalEll_eq_sum_of_subset (p + q) hsub,
      evalEll_eq_sum_of_subset p Finset.subset_union_left,
      evalEll_eq_sum_of_subset q Finset.subset_union_right,
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [MvPolynomial.coeff_add, mul_add]

theorem evalEll_smul {K : Type*} [CommRing K] (c : K) (p : MvPolynomial (Fin 4) K) :
    evalEll K (c • p) = c * evalEll K p := by
  classical
  have hsub : (c • p).support ⊆ p.support := by
    intro e he
    have hne := MvPolynomial.mem_support_iff.mp he
    rw [MvPolynomial.coeff_smul, smul_eq_mul] at hne
    exact MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne)
  rw [evalEll_eq_sum_of_subset (c • p) hsub, evalEll, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [MvPolynomial.coeff_smul, smul_eq_mul]; ring

theorem evalEll_sum {K ι : Type*} [CommRing K] (s : Finset ι) (f : ι → MvPolynomial (Fin 4) K) :
    evalEll K (∑ i ∈ s, f i) = ∑ i ∈ s, evalEll K (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [evalEll_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, evalEll_add, ih, Finset.sum_insert ha]

theorem evalEll_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (p : MvPolynomial (Fin 4) R) :
    evalEll S (MvPolynomial.map φ p) = φ (evalEll R p) := by
  rw [p.as_sum, map_sum, evalEll_sum, evalEll_sum, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [MvPolynomial.map_monomial, evalEll_monomial, evalEll_monomial, map_mul, map_intCast]

private theorem evalEll_monomial_mul_evalMvZ (a0 a1 a2 a3 : ℕ) (p : SparsePolyZ) :
    evalEll ℤ (monomial (toExp ![a0, a1, a2, a3]) (1 : ℤ) * evalMvZ ℤ p) =
      evalEllShiftList a0 a1 a2 a3 p := by
  induction p with
  | nil => simp [evalMvZ, evalEllShiftList, evalEll_zero]
  | cons t rest ih =>
      rcases t with ⟨e0, e1, e2, e3, c⟩
      simp only [evalMvZ, mul_add, evalEll_add, MvPolynomial.monomial_mul, one_mul,
        evalEll_monomial, evalEllShiftList, ih, Finsupp.coe_add, Pi.add_apply, toExp_apply,
        Int.cast_id]
      rfl

private theorem evalEll_mul_evalMvZ (p q : SparsePolyZ) :
    evalEll ℤ (evalMvZ ℤ p * evalMvZ ℤ q) = evalEllMulList p q := by
  induction p with
  | nil => simp [evalMvZ, evalEllMulList, evalEll_zero]
  | cons t rest ih =>
      rcases t with ⟨a0, a1, a2, a3, ca⟩
      rw [evalMvZ, add_mul, evalEll_add, ih, evalEllMulList]
      simp only [Int.cast_id]
      congr 1
      have hsm : monomial (toExp ![a0, a1, a2, a3]) ca = ca • monomial (toExp ![a0, a1, a2, a3]) (1 : ℤ) := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [hsm, smul_mul_assoc, evalEll_smul, evalEll_monomial_mul_evalMvZ]

private theorem evalEll_Q2_vanish : ∀ a0 a1 a2 a3 : Fin 8,
    a0.val + a1.val + a2.val + a3.val = 7 → evalEllShiftList a0.val a1.val a2.val a3.val spZ_Q2 = 0 := by decide
private theorem evalEll_h_vanish : ∀ a0 a1 a2 a3 : Fin 7,
    a0.val + a1.val + a2.val + a3.val = 6 → evalEllShiftList a0.val a1.val a2.val a3.val spZ_h = 0 := by decide
private theorem evalEll_3Q1sq_vanish : ∀ a0 a1 a2 a3 : Fin 6,
    a0.val + a1.val + a2.val + a3.val = 5 → evalEllShiftList a0.val a1.val a2.val a3.val spZ_3Q1sq = 0 := by decide
private theorem evalEll_g2_vanish : ∀ a0 a1 a2 a3 : Fin 6,
    a0.val + a1.val + a2.val + a3.val = 5 → evalEllShiftList a0.val a1.val a2.val a3.val spZ_g2 = 0 := by decide
private theorem evalEll_test_ne_zero_sp : evalEllMulList spZ_testPrefix spZ_dh ≠ 0 := by decide

private theorem evalEll_mul_gen_zero {K : Type*} [CommRing K] {d : ℕ}
    (g : MvPolynomial (Fin 4) ℤ) (hg_hom : g.IsHomogeneous d) (hd : d ≤ 9)
    (hvan : ∀ a0 a1 a2 a3 : ℕ, a0 + a1 + a2 + a3 = 9 - d →
      evalEll ℤ (monomial (toExp ![a0, a1, a2, a3]) (1 : ℤ) * g) = 0)
    (c : MvPolynomial (Fin 4) K) :
    evalEll K (c * MvPolynomial.map (Int.castRingHom K) g) = 0 := by
  rw [c.as_sum, Finset.sum_mul, evalEll_sum]
  apply Finset.sum_eq_zero
  intro e _
  have hsm : monomial e (c.coeff e) = c.coeff e • monomial e (1 : K) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hsm, smul_mul_assoc, evalEll_smul]
  have he_eq : e = toExp ![e 0, e 1, e 2, e 3] := by ext i; fin_cases i <;> rfl
  by_cases hdeg : e 0 + e 1 + e 2 + e 3 = 9 - d
  · have hmap : monomial e (1 : K) * MvPolynomial.map (Int.castRingHom K) g =
        MvPolynomial.map (Int.castRingHom K) (monomial (toExp ![e 0, e 1, e 2, e 3]) (1 : ℤ) * g) := by
      rw [map_mul, MvPolynomial.map_monomial, map_one (Int.castRingHom K), ← he_eq]
    rw [hmap, evalEll_map, hvan (e 0) (e 1) (e 2) (e 3) hdeg, map_zero, mul_zero]
  · suffices h0 : evalEll K (monomial e (1 : K) * MvPolynomial.map (Int.castRingHom K) g) = 0 by
      rw [h0, mul_zero]
    unfold evalEll
    apply Finset.sum_eq_zero
    intro m hm
    have hm_ne : (monomial e (1 : K) * MvPolynomial.map (Int.castRingHom K) g).coeff m ≠ 0 :=
      MvPolynomial.mem_support_iff.mp hm
    rw [mul_comm, MvPolynomial.coeff_mul_monomial'] at hm_ne
    split_ifs at hm_ne with hle
    · rw [MvPolynomial.coeff_map] at hm_ne
      have hnz : g.coeff (m - e) ≠ 0 := fun h => hm_ne (by simp [h])
      have hgd := isHomogeneous_coeff_deg hg_hom hnz
      have h0 := hle 0; have h1 := hle 1; have h2 := hle 2; have h3 := hle 3
      simp only [Finsupp.coe_tsub, Pi.sub_apply] at hgd
      have hne9 : m 0 + m 1 + m 2 + m 3 ≠ 9 := by omega
      have hell0 : ellOfQuad (m 0) (m 1) (m 2) (m 3) = 0 := by
        unfold ellOfQuad; simp [hne9]
      rw [hell0, Int.cast_zero, zero_mul]
    · exact (hm_ne rfl).elim

private theorem eq_evalMvZ_dh : seedDhZ = evalMvZ ℤ spZ_dh := by
  change (∑ i : Fin 8, monomial (toExp (AMons i)) (seedTangentZ ⟨29 + i.val, by omega⟩)) +
    (∑ i : Fin 8, monomial (toExp (BMons i)) (seedTangentZ ⟨37 + i.val, by omega⟩)) =
    evalMvZ ℤ (spZ_dhA ++ spZ_dhB)
  rw [sum_monomial_eq_evalMvZ AMons (fun i => seedTangentZ ⟨29 + i.val, by omega⟩) spZ_dhA (by decide),
    sum_monomial_eq_evalMvZ BMons (fun i => seedTangentZ ⟨37 + i.val, by omega⟩) spZ_dhB (by decide),
    ← evalMvZ_append]

private theorem eq_evalMvZ_test : seedTestZ = evalMvZ ℤ spZ_testPrefix * evalMvZ ℤ spZ_dh := by
  have hexp : Finsupp.single (0 : Fin 4) 3 + Finsupp.single (2 : Fin 4) 1 = toExp ![3, 0, 1, 0] := by
    ext i; fin_cases i <;> simp
  have hX3 : -((MvPolynomial.X 0 : MvPolynomial (Fin 4) ℤ) ^ 3 * MvPolynomial.X 2) =
      monomial (toExp ![3, 0, 1, 0]) (-1 : ℤ) := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul,
      hexp, ← map_neg (MvPolynomial.monomial (toExp ![3, 0, 1, 0]))]
  rw [seedTestZ, neg_mul, ← mul_neg, hX3, mul_comm seedQ1, eq_evalMvZ_Q1, eq_evalMvZ_dh,
    spZ_testPrefix, evalMvZ_mulTermSpZ]
  simp only [Int.cast_id]

theorem seed_test_not_mem_artinian (K : Type*) [Field K] [CharZero K] :
    MvPolynomial.map (Int.castRingHom K) seedTestZ ∉
      Ideal.span (Set.range (fun j : Fin 4 => MvPolynomial.map (Int.castRingHom K) (artinianGensZ j))) := by
  intro hmem
  rw [Ideal.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨c, hc⟩ := hmem
  have h0 : evalEll K (MvPolynomial.map (Int.castRingHom K) seedTestZ) = 0 := by
    rw [← hc, evalEll_sum]
    apply Finset.sum_eq_zero
    intro j _
    fin_cases j
    · exact evalEll_mul_gen_zero seedQ2 seedQ2_homog (by omega)
        (fun a0 a1 a2 a3 hdeg => by
          rw [eq_evalMvZ_Q2, evalEll_monomial_mul_evalMvZ]
          exact evalEll_Q2_vanish ⟨a0, by omega⟩ ⟨a1, by omega⟩ ⟨a2, by omega⟩ ⟨a3, by omega⟩ hdeg)
        (c 0)
    · exact evalEll_mul_gen_zero seedCurveH seedCurveH_homog (by omega)
        (fun a0 a1 a2 a3 hdeg => by
          rw [eq_evalMvZ_h, evalEll_monomial_mul_evalMvZ]
          exact evalEll_h_vanish ⟨a0, by omega⟩ ⟨a1, by omega⟩ ⟨a2, by omega⟩ ⟨a3, by omega⟩ hdeg)
        (c 1)
    · exact evalEll_mul_gen_zero ((3 : ℤ) • seedQ1 ^ 2) seed3Q1sq_homog (by omega)
        (fun a0 a1 a2 a3 hdeg => by
          rw [eq_evalMvZ_3Q1sq, evalEll_monomial_mul_evalMvZ]
          exact evalEll_3Q1sq_vanish ⟨a0, by omega⟩ ⟨a1, by omega⟩ ⟨a2, by omega⟩ ⟨a3, by omega⟩ hdeg)
        (c 2)
    · exact evalEll_mul_gen_zero seedG2 seedG2_homog (by omega)
        (fun a0 a1 a2 a3 hdeg => by
          rw [eq_evalMvZ_g2, evalEll_monomial_mul_evalMvZ]
          exact evalEll_g2_vanish ⟨a0, by omega⟩ ⟨a1, by omega⟩ ⟨a2, by omega⟩ ⟨a3, by omega⟩ hdeg)
        (c 3)
  rw [evalEll_map, eq_evalMvZ_test, evalEll_mul_evalMvZ] at h0
  exact Int.cast_ne_zero.mpr evalEll_test_ne_zero_sp h0

end SeedArtinianDualProof

end FptNormContactSeed

universe u

theorem solution : FptNormContactSeed.SeedJacDualBundle.{u} :=
  ⟨FptNormContactSeed.seed_jac_sub_det_ne_zero_field,
   FptNormContactSeed.seed_jac_mulVec_tangentZ,
   FptNormContactSeed.seed_test_not_mem_artinian⟩
